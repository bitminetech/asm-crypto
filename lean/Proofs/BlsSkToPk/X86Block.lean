import Proofs.BlsSkToPk.X86Start
import Proofs.BlsG1Neg.X86CopyMemory
import Proofs.BlsFp12Conjugate.CopyMemory

namespace Crypto.BlsSkToPk.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Mul.Standard.X86_64 (copyOne copy_one oneWrites)
open Crypto.BlsG1Add.Standard.X86_64 (copyValue)
open Crypto.BlsG1Add.ARM64 (storeWords)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsG1Double (pointRegion)

set_option maxRecDepth 22000
set_option maxHeartbeats 5500000

theorem stores (s : Cpu) :
    storeWords (s.regs.get .rdx) (byteView s.mem) (oneWrites (copyValue s) 6) =
      copyWords (byteView s.mem) (s.regs.get .rdx) (s.regs.get .rcx) 6 := by
  rfl

theorem xy_effect (s : Cpu) (live : s.ms = none)
    (sv : (copyRegion (s.regs.get .rcx) 12).Valid)
    (dv : (copyRegion (s.regs.get .rdx) 12).Valid)
    (sep : (copyRegion (s.regs.get .rcx) 12).Disjoint (copyRegion (s.regs.get .rdx) 12)) :
    let t := execute generatorCopy s
    byteView t.mem = copyWords (byteView s.mem) (s.regs.get .rdx) (s.regs.get .rcx) 12 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ t.rip = s.rip + 168#64 ∧
    t.regs.get .rbp = s.regs.get .rbp := by
  rw [copy_bytes.1]
  have h := copy_sequence 12 s live
  refine ⟨?_,h.kept _ (by decide) (by decide) (by decide),h.live,h.pc,
    h.kept _ (by decide) (by decide) (by decide)⟩
  rw [h.memory]
  exact copied_words_memory _ _ _ _ sv dv sep

theorem one_effect (s : Cpu) (live : s.ms = none)
    (sv : (⟨s.regs.get .rcx,48⟩ : Region).Valid)
    (dv : (pointRegion (s.regs.get .rdx)).Valid)
    (sep : (pointRegion (s.regs.get .rdx)).Disjoint ⟨s.regs.get .rcx,48⟩) :
    let t := execute oneCopy s
    byteView t.mem = copyWords (byteView s.mem) (s.regs.get .rdx) (s.regs.get .rcx) 6 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ t.rip = s.rip + 46#64 ∧
    t.regs.get .rbp = s.regs.get .rbp := by
  rw [copy_bytes.2]
  have h := copy_one s live sv dv sep 6 (by decide)
  exact ⟨h.memory.trans (stores s),h.stable _ (by decide),h.live,h.pc,h.stable _ (by decide)⟩

end Crypto.BlsSkToPk.X86_64
