import Proofs.KzgChallenge.RISCVReject
import Proofs.KzgChallenge.RISCVDomain
import Proofs.KzgChallenge.RISCVCopyTrace

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_sp enteredFrame_pc enteredFrame_reg enteredFrame_outside)

def framed (s : CPU) : CPU := enteredFrame .key s
def headerState (s : CPU) : CPU := annotated (savedArgs (Qualified.passed (framed s)))
def prefixState (base : Addr) (s : CPU) : CPU := writtenDomain (headerState s) (domainStart base)
def blobStart (base : Addr) (s : CPU) : CPU := readyBlob (prefixState base s)

def prefixWord (i : Nat) : Addr :=
  [131200#64, 24#64, 131152#64, domainLowWord, domainHighWord, 0#64, blobLengthWord][i]!

theorem saved_arguments (s : CPU) :
    (headerState s).reg 9#5 = s.reg 13#5 ∧
    (headerState s).reg 18#5 = s.reg 10#5 ∧
    (headerState s).reg 19#5 = s.reg 11#5 ∧
    (headerState s).reg 20#5 = scratchData s := by
  simp (config := {decide := true}) [headerState, annotated, savedArgs, Qualified.passed, framed, enteredFrame_reg, scratchData]

theorem blob_regs (base : Addr) (s : CPU) :
    (blobStart base s).reg 14#5 = s.reg 10#5 ∧
    (blobStart base s).reg 13#5 = scratchData s + 56#64 ∧
    (blobStart base s).reg 15#5 = 131072#64 ∧
    (blobStart base s).reg 9#5 = s.reg 13#5 ∧
    (blobStart base s).reg 19#5 = s.reg 11#5 ∧
    (blobStart base s).reg 20#5 = scratchData s := by
  simp (config := {decide := true}) [blobStart, readyBlob, prefixState, writtenDomain, saved_arguments]

theorem metadata_pc (s : CPU) : (headerState s).pc = s.pc + 84#64 := by
  simp [headerState, annotated, savedArgs, Qualified.passed, framed, enteredFrame_pc, BitVec.add_assoc]

theorem blob_pc (base : Addr) (s : CPU) : (blobStart base s).pc = s.pc + 130#64 := by
  simp [blobStart, readyBlob, prefixState, writtenDomain, metadata_pc, BitVec.add_assoc]

theorem blob_stack (base : Addr) (s : CPU) : (blobStart base s).reg 2#5 = s.reg 2#5 - 112#64 := by
  simp (config := {decide := true}) [blobStart, readyBlob, prefixState, writtenDomain, headerState, annotated,
    savedArgs, Qualified.passed, framed, enteredFrame_sp, Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize]

private def metaWords (m : Arm64.Memory) (p : Addr) : Arm64.Memory :=
  ((m.write64 p 131200#64).write64 (p + 8#64) 24#64).write64 (p + 16#64) 131152#64

private def domainWords (m : Arm64.Memory) (p : Addr) : Arm64.Memory :=
  let pair := (m.write64 (p + 24#64) domainLowWord).write64 (p + 32#64) domainHighWord
  (pair.write64 (p + 40#64) 0#64).write64 (p + 48#64) blobLengthWord

private theorem meta_mem (s : CPU) :
    (headerState s).mem = metaWords (framed s).mem (scratchData s) := by
  simp (config := {decide := true}) [headerState, annotated, savedArgs, Qualified.passed, framed, enteredFrame_reg, metaWords, scratchData]

private theorem domain_mem (s : CPU) (pool : Addr) :
    (writtenDomain s pool).mem = domainWords s.mem (s.reg 20#5) := rfl

private theorem prefix_writes (m : Arm64.Memory) (p : Addr) :
    domainWords (metaWords m p) p = writeWords m p prefixWord 7 := by
  have zero : prefixWord 0 = 131200#64 := rfl
  have one : prefixWord 1 = 24#64 := rfl
  have two : prefixWord 2 = 131152#64 := rfl
  have three : prefixWord 3 = domainLowWord := rfl
  have four : prefixWord 4 = domainHighWord := rfl
  have five : prefixWord 5 = 0#64 := rfl
  have six : prefixWord 6 = blobLengthWord := rfl
  simp only [writeWords, zero, one, two, three, four, five, six, metaWords, domainWords]
  change _ = (((((((m.write64 (p + 0#64) 131200#64).write64 (p + 8#64) 24#64).write64 (p + 16#64) 131152#64).write64 (p + 24#64) domainLowWord).write64
    (p + 32#64) domainHighWord).write64 (p + 40#64) 0#64).write64 (p + 48#64) blobLengthWord)
  rw [BitVec.add_zero]

theorem header_memory (s : CPU) :
    (headerState s).mem = writeWords (framed s).mem (scratchData s) prefixWord 3 := by
  rw [meta_mem]
  have zero : prefixWord 0 = 131200#64 := rfl
  have one : prefixWord 1 = 24#64 := rfl
  have two : prefixWord 2 = 131152#64 := rfl
  simp only [writeWords, zero, one, two, metaWords]
  let p := scratchData s
  let m := (framed s).mem
  change _ = (((m.write64 (p + 0#64) 131200#64).write64 (p + 8#64) 24#64).write64 (p + 16#64) 131152#64)
  rw [BitVec.add_zero]

theorem prefix_memory (base : Addr) (s : CPU) :
    (blobStart base s).mem = writeWords (framed s).mem (scratchData s) prefixWord 7 := by
  change (writtenDomain (headerState s) (domainStart base)).mem = _
  rw [domain_mem, meta_mem, (saved_arguments s).2.2.2]
  exact prefix_writes _ _

end Crypto.Kzg.Challenge.RISCV64
