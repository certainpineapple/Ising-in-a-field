# Verification scope / 核验范围

Each published computation is accompanied by its input conventions, a command and an explicit
description of the comparison. Mathematical arguments, finite arithmetic and numerical evidence
have different scopes. Manuscript proofs are candidates for independent review.

## Concordance

Run the following command with Python 3.10 or later at the repository root.

~~~sh
python scripts/coverage.py
~~~

It checks the set of 299 distinct source IDs and the format of the stored SHA-256 fingerprints.
It checks that source cross-links refer to known records, that each editorial assignment points
to a unique label in the TeX files, and that the published table matches these inputs.
It cannot authenticate unpublished files from their fingerprints alone or establish the
mathematical correctness of a proof.

## 中文说明

上述命令检查 299 个编号的完整性、摘要格式、记录间链接、稿件标签和对照表的一致性。没有原件时，仅凭摘要不能复验原件。程序成功运行只说明通过了所列的有限检查。所有数学证明均供独立复核。
