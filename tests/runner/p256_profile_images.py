"""Select and authenticate the P-256 object in each requested archive."""

from check_arm64_artifacts import CORE_OBJECTS, archive_object, require


def packages(build, isa, all_profiles):
    platforms = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
    tags = ("", "-sha") if all_profiles and isa != "riscv64" else ("",)
    for platform in platforms:
        directory = build / f"{platform}-{isa}"
        obj = (directory / "p256.o").read_bytes()
        for tag in tags:
            target = directory.name + tag
            members = list(CORE_OBJECTS)
            if tag:
                members[0] = "sha256x.o"
                if isa == "x86_64":
                    members[-1] = members[-1].replace(".o", "x.o")
            library = directory / f"libasm-crypto{tag}.a"
            archive = library.read_bytes()
            require(archive_object(archive, "p256.o", expected_members=tuple(members)) == obj,
                    f"{target}: p256.o differs from the archive")
            runner = directory / ("runner" + tag + (".exe" if platform == "windows" else ""))
            yield platform, target, library, archive, obj, runner
