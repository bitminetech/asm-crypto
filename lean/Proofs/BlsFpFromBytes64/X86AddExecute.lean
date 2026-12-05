import Proofs.BlsFpFromBytes64.X86AddStage

namespace Crypto.BlsFpFromBytes64.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpAdd.X86_64 (Grants Boundary)
open Crypto.ChaCha20.X86_64 (execute)

abbrev addCode := Crypto.BlsFpAdd.X86_64.code

theorem execute_add {base : Val} (c : Invocation base) {u : Cpu}
    (pc : u.rip = Image.add.address base) (live : u.ms = none)
    (loaded : Crypto.X86_64.FieldReplay.loaded Image.add.bytes (Image.add.address base) u)
    (granted : Grants (Image.add.address base) c.authority 0 u) :
    ∃ events, LinkedReplay (family base) c.authority u events (execute addCode u) ∧
      Crypto.P256.ModAdd.X86_64.Replay Image.add.bytes (Image.add.address base) c.authority
        u Crypto.BlsFpAdd.X86_64.program events (execute addCode u) := by
  obtain ⟨events, run⟩ := Crypto.BlsFpAdd.X86_64.path pc loaded live granted (c.codeAuthority .add).separate
  exact ⟨events, add_family run, run⟩

end Crypto.BlsFpFromBytes64.X86_64
