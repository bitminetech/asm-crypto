import Proofs.BlsFpFromBytes64.X86AddStage

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpAdd.X86_64.Standard (EntryGrants entry_path)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)

abbrev addCode := Crypto.BlsFpAdd.X86_64.Standard.fullCode

theorem execute_add {base : Val} (c : Invocation profile base) {u : Cpu}
    (pc : u.rip = Image.add.address base) (live : u.ms = none)
    (loaded : Crypto.X86_64.FieldReplay.loaded (Image.add.bytes profile) (Image.add.address base) u)
    (granted : EntryGrants (Image.add.address base) c.authority u) :
    ∃ events, LinkedReplay (family profile base) c.authority u events (execute addCode u) ∧
      Crypto.P256.ModAdd.X86_64.Replay (Image.add.bytes profile) (Image.add.address base) c.authority
        u addCode events (execute addCode u) := by
  obtain ⟨events, run⟩ := entry_path pc loaded live ⟨(c.codeAuthority .add).code, (c.codeAuthority .add).separate⟩ granted
  exact ⟨events, add_family run, run⟩

end Crypto.BlsFpFromBytes64.X86_64
