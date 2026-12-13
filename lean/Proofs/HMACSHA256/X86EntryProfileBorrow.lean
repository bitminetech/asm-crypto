import Proofs.HMACSHA256.X86FinishSchedule
import Proofs.HMACSHA256.X86EntryProfileResources

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Baseline Crypto.Reference
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem profile_entry_narrowed {fast os base s input message kn mn capacity authority}
    (g : ProfileEntryCaller fast os base s input message kn mn capacity authority) :
    ProfileEntryCaller fast os base s input message kn mn capacity
      (profileEntryAuthority fast os base s kn mn capacity authority) := by
  exact { g with
    keyRead := fun p h => ⟨g.keyRead p h, .inl (.inr (.inl h))⟩
    messageRead := fun p h => ⟨g.messageRead p h, .inl (.inr (.inr (.inl h)))⟩
    scratchRead := fun p h => ⟨g.scratchRead p h, .inr (.inr (.inl h))⟩
    scratchWrite := fun p h => ⟨g.scratchWrite p h, .inr (.inl h)⟩
    macWrite := fun p h => ⟨g.macWrite p h, .inr (.inr h)⟩
    stackRead := fun p h => ⟨g.stackRead p h, .inr (.inl h)⟩
    stackWrite := fun p h => ⟨g.stackWrite p h, .inl h⟩
    returnRead := fun p h => ⟨⟨(g.returnRead p h).1, .inl (.inr (.inr (.inr h)))⟩, (g.returnRead p h).2⟩
    shaRead := fun p h => ⟨g.shaRead p h, .inl (.inl (.inr (.inr (.inr h))))⟩
    execute := fun p h => ⟨g.execute p h, .inl (.inl h)⟩ }

theorem profile_entry_no_code_write {fast os base s input message kn mn capacity authority}
    (g : ProfileEntryCaller fast os base s input message kn mn capacity authority) (p : Val)
    (code : ProfileEntryImages fast os base p) :
    ¬ (profileEntryAuthority fast os base s kn mn capacity authority).writable p := by
  rintro ⟨_, stack | scratch | mac⟩
  · exact g.stackText p stack code
  · exact g.scratchText p scratch code
  · exact g.macText p mac code

theorem profile_entry_scoped (fast : Bool) (os : KeyProfile.System) (base : Val) (s : Cpu)
    (kn mn capacity : Nat) (authority : Authority) :
    ScopedAuthority (profileEntryScope fast os base s kn mn capacity)
      (profileEntryAuthority fast os base s kn mn capacity authority) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

end Crypto.HMACSHA256.X86_64
