# G、H 材料边界

来源为 [LawRefBook/Laws](https://github.com/LawRefBook/Laws/tree/8d57497a5ccc2961de01be76bde61f8a34dd3589) 公开镜像，提交 8d57497a5ccc2961de01be76bde61f8a34dd3589，提交者时戳 2026-12-17T16:41:33+11:00。仓库 README 描述了对法规及案例按章节加工的方法，未找到整体再分发许可。材料为第三方 Markdown 转录，无法据此确认官网逐字一致、现行效力或其余元数据真实性。最高法官网未用条目 HEAD 经内外两次检查均在 CONNECT 阶段返回 403。未重下旧案。

- G 组按司法解释目录及文件名前缀「最高人民法院关于适用《民法典》」全取 9 项。题名去除文件扩展名和末尾括号日期，两篇婚姻家庭归入同一主题家族，合计 8 个家族。仅做司法解释引文核对，不能称为 9 件办案。
- H 组在 52 个案例文件名中与 B4 的 266 项最高法目录按短标题精确交集 3 项。第 17 号正文已见，剔除。第 23、79 号在 B1 文件中均无同名或同 URL，B1 三页原文与两案 URL 不同，B4 已取 146 份正文也无两案，目录题名已知，正文盲留。两案同属消费购物，保守计作一个家族。目录身份不等于转录忠实或未见的底座训练数据。其余 49 项未从题名定位到公报、司法文书或指导案例的可靠身份，不采用。法源、案号、文书内容须另验。
- 权利线索为《中华人民共和国著作权法》第五条第一项，同一镜像下民法商法/著作权法(2020-11-11).md，Git blob 81e583dca4eb3f336596b08877bf7a79f1e45448。法律、法规及国家机关具有司法性质的文件等不适用该法。此边界不当然涵盖编辑加工、解读、案例汇编或第三方标注，不认定存在开放训练许可。仅私有研究核对公开材料。原字节、原文、完整摘录、含原文回执均不入仓，禁止训练、公开转发或商用推定。H 组若实际发现来源偏差、非正式评述或隐私问题应隔离并记未证。

在 Linux、Git 2.56.1、Python 3.12 执行。源仓只取元数据和已指定的 blob，不运行远端代码。先使用第一条生成元数据，冻结实验和元数据摘要后才执行其余对应组命令。执行工作副本须保持 fork_b4 初始 index.json 和 data/cases 内容。

```sh
python3 -B obtain.py /workspace/b5-sources --work /workspace/b4-work
python3 -B obtain.py /workspace/b5-sources --work /workspace/b4-work --read G
python3 -B obtain.py /workspace/b5-sources --work /workspace/b4-work --read H
```

metadata.json 和 case_metadata.json 分别冻结 G、H 组目录，按 Git 路径顺序，path 为仓内源路径，url 为固定提交及转义路径，git_blob 为 Git 对象名。实际读取后严格校验 Git blob、UTF-8 解码，保留原字节为 text/ 加 URL 的 SHA256 前 16 位再加 .txt。实际长度与 SHA256 进入 inputs.json 和 case_inputs.json。仅据模板预计原文是 Markdown，可能带前置信息及章节标题，未打开材料确认格式。未下载前 Git tree 不含具体文件大小。
