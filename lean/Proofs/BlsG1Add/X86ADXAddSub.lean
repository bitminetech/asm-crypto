import Proofs.BlsG1Add.X86ADXStage
import Proofs.BlsFpAdd.X86StandardEntryPath
import Proofs.BlsFpSub.X86StandardEntryPath
import Proofs.BlsFpSub.X86StandardEntrySerial

set_option autoImplicit false

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.BlsG1Add.X86_64
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg.ARM64 (writeWords)

theorem execute_add {base : Val} {s : Cpu} {authority : Authority}
    (pc : s.rip = Image.add.address base)
    (placed : loaded Crypto.BlsFpAdd.StandardImage.x86Instructions (Image.add.address base) s)
    (live : s.ms = none)
    (boundary : Crypto.BlsFpAdd.X86_64.Standard.Boundary
      (execute Crypto.BlsFpAdd.X86_64.Standard.entryMoves s))
    (code : Crypto.Poly1305.X86_64.CodeAuthority Crypto.BlsFpAdd.StandardImage.x86Instructions
      (Image.add.address base) authority)
    (grants : Crypto.BlsFpAdd.X86_64.Standard.EntryGrants (Image.add.address base) authority s) :
    let out := execute Crypto.BlsFpAdd.X86_64.Standard.fullCode s
    let a := memoryWords s (s.regs.get .rdi)
    let b := memoryWords s (s.regs.get .rsi)
    ∃ events, LinkedReplay (family base) authority s events out ∧
      byteView out.mem = writeWords (writeWords (byteView s.mem) (s.regs.get .rdx)
        (Crypto.BlsFpSub.addLimbs a b).1) (s.regs.get .rdx) (Crypto.BlsFpAdd.addResidues a b) ∧
      out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.regs.get .rax = 0#64 := by
  obtain ⟨events, run⟩ := Crypto.BlsFpAdd.X86_64.Standard.entry_path pc placed live code grants
  exact ⟨events, lift_add run, Crypto.BlsFpAdd.X86_64.Standard.entry_serial s live boundary⟩

theorem execute_subtract {base : Val} {s : Cpu} {authority : Authority}
    (pc : s.rip = Image.sub.address base)
    (placed : loaded Crypto.BlsFpSub.StandardImage.x86Instructions (Image.sub.address base) s)
    (live : s.ms = none)
    (boundary : Crypto.BlsFpSub.X86_64.Standard.Boundary
      (execute Crypto.BlsFpSub.X86_64.Standard.entryMoves s))
    (code : Crypto.Poly1305.X86_64.CodeAuthority Crypto.BlsFpSub.StandardImage.x86Instructions
      (Image.sub.address base) authority)
    (grants : Crypto.BlsFpSub.X86_64.Standard.EntryGrants (Image.sub.address base) authority s) :
    let out := execute Crypto.BlsFpSub.X86_64.Standard.fullCode s
    let a := memoryWords s (s.regs.get .rdi)
    let b := memoryWords s (s.regs.get .rsi)
    ∃ events, LinkedReplay (family base) authority s events out ∧
      byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rdx) (Crypto.BlsFpSub.subtractResidues a b) ∧
      out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.regs.get .rax = 0#64 := by
  obtain ⟨events, run⟩ := Crypto.BlsFpSub.X86_64.Standard.entry_path pc placed live code grants
  exact ⟨events, lift_sub run, Crypto.BlsFpSub.X86_64.Standard.entry_serial s live boundary⟩

end Crypto.BlsG1Add.Standard.X86_64.ADX
