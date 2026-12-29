"""Transport-only unit tests. These artificial identifiers are never teacher evidence."""
import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import Mock

from audit_capture import inspect_run,link,strict
from capture import read_request
from official import allowed,urls


class Transport(unittest.TestCase):
    def setUp(self):
        self.previous = dict(messages=[dict(role='user',content='')],
                             tools=[dict(type='function',function=dict(name='test',parameters={}))])
        self.output = dict(at_limit=False,raw='unit test only')
        self.parser = Mock(response_schema={'unit_test':True})
        self.parser.parse_response.return_value = dict(tool_calls=[
            dict(function=dict(name='test',arguments={'i':i})) for i in range(2)])
        self.calls = [dict(id=str(i),type='function',function=dict(name='test',arguments=json.dumps({'i':i})))
                      for i in range(2)]
        self.next = dict(tools=self.previous['tools'],messages=self.previous['messages']+
                         [dict(role='assistant',content=None,tool_calls=self.calls)]+
                         [dict(role='tool',tool_call_id=str(i),content='') for i in (1,0)])

    def status(self):
        return link(self.previous,self.output,read_request(json.dumps(self.next)),self.parser)

    def test_reversed_parallel_receipt_ids(self):
        self.assertEqual(self.status(),'prefix_linked')
        self.parser.parse_response.assert_called_once_with(self.output['raw'])

    def test_numeric_string_is_not_integer(self):
        self.calls[0]['function']['arguments'] = dict(i='0')
        self.assertEqual(self.status(),'tool_or_argument_mismatch')

    def test_duplicate_or_missing_receipts(self):
        self.next['messages'][-1]['tool_call_id']='1'
        self.assertEqual(self.status(),'receipt_ids_mismatch')
        self.next['messages'].pop()
        self.assertEqual(self.status(),'receipt_ids_mismatch')

    def test_ambiguous_ids(self):
        self.calls[0]['id']='1'
        self.assertEqual(self.status(),'ambiguous_call_id')

    def test_unsupported_parser(self):
        self.parser.response_schema=None
        self.assertEqual(self.status(),'no_official_response_schema')
        self.parser.parse_response.assert_not_called()

    def test_truncation(self):
        self.output['at_limit']=True
        self.assertEqual(self.status(),'generation_limit')
        self.parser.parse_response.assert_not_called()

    def test_changed_prefix(self):
        self.next['messages'][0]=dict(role='user',content='other')
        self.assertEqual(self.status(),'prefix_changed')

    def test_missing_declaration(self):
        self.previous['tools']=[]
        self.assertEqual(self.status(),'tool_not_offered')

    def test_reject_ambiguous_json_or_answer(self):
        with self.assertRaises(ValueError):
            strict('{"a":1,"a":2}')
        with self.assertRaises(ValueError):
            read_request(json.dumps(dict(self.previous,answer=True)))

    def test_incomplete_capture_fails_closed(self):
        with TemporaryDirectory() as d:
            with self.assertRaisesRegex(ValueError,'incomplete capture'):
                inspect_run(Path(d))

    def test_two_destinations_only(self):
        self.assertEqual(len(urls()),9)
        for s in ['http://huggingface.co','https://huggingface.co.example.org',
                  'https://huggingface.co@other.invalid','https://other@cas-bridge.xethub.hf.co']:
            with self.assertRaises(ValueError):
                allowed(s)


if __name__=='__main__':
    unittest.main()
