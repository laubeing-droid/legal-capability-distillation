"""Offline readiness check only. Does not instantiate a model or emit example predictions."""
from pathlib import Path
from importlib.metadata import version
import inspect
import json
import os
import sys
from official import urls
from capture import SPEC,digest

os.environ.update(HF_HUB_OFFLINE='1',TRANSFORMERS_OFFLINE='1',HF_HUB_DISABLE_TELEMETRY='1')
from transformers import AutoProcessor, Qwen3_5ForConditionalGeneration

cls = Qwen3_5ForConditionalGeneration
packages = {name:version(name) for name in ('torch','torchvision','transformers','tokenizers',
                                           'huggingface-hub','safetensors','Pillow')}
report = dict(cpu_runtime=packages,python=sys.version.split()[0],processor=AutoProcessor.__name__,
              class_name=cls.__name__,implementation_sha256=digest(Path(inspect.getfile(cls))),
              generated_logits_supported='output_logits' in inspect.getsource(cls.generate)
              or 'output_logits' in inspect.getsource(cls._sample),
              model_loaded=False,inference_executed=False,urls=len(urls()))
if len(sys.argv)==2:
    files = Path(sys.argv[1])/'vl.json.receipt'
    expected = json.loads(Path(__file__).with_name('assets.json').read_bytes())['archive'][files.name]
    if digest(files)!=expected:
        raise ValueError('receipt digest')
    items = json.loads(files.read_bytes())
    for item in items:
        name = Path(item['path']).name
        if item['url']!=urls()[name] or SPEC['files'][name]!={k:item[k] for k in ('sha256','bytes')}:
            raise ValueError(name)
    if set(urls())!={Path(r['path']).name for r in items}:
        raise ValueError('incomplete source')
    report.update(official_receipt_sha256=expected,verified_files_in_manifest=len(items))
print(json.dumps(report,indent=2))
