#!/usr/bin/env python3
"""Bind the public wrapper and its complete SHA-512 call graph in 13 profiles."""

import json

from check_sha512_final_linked_images import ROOT, exact_images
from check_arm64_artifacts import require


def check(build, nm="llvm-nm", root=ROOT, *, machlink="ld64.lld"):
    report = dict(exact_images(build, nm, root, machlink, update_constants=True))
    require(len(report) == 13 and sum(target.endswith("-sha") for target in report) == 6,
            "SHA-512 one-shot requires seven baseline and six accelerated profiles")
    # JSON receipts store call-site offsets as object keys.
    return json.loads(json.dumps(report))
