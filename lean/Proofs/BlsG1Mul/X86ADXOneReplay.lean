import Proofs.BlsG1Mul.X86OneCopyGrants
import Proofs.BlsG1Mul.X86ADXOnePhase

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants data_grants_append execute_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
open Crypto.BlsG1Mul.Standard.X86_64 (CopyFacts copy_one_grants)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem one_phase_replay {base : Val} {auth : Authority} (s : Cpu) (second : Bool)
    (live : s.ms = none) (pc : s.rip = base + if second then 274#64 else 213#64)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (poolValid : (⟨oneLiteral base,48⟩ : Region).Valid)
    (dstValid : (pointRegion (s.regs.get .rsp + (if second then 192#64 else 144#64))).Valid)
    (apart : (pointRegion (s.regs.get .rsp + (if second then 192#64 else 144#64))).Disjoint ⟨oneLiteral base,48⟩)
    (read : ∀ i : Fin 6, ReadWord auth (oneLiteral base+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (write : ∀ i : Fin 6, WriteWord auth (s.regs.get .rsp+(if second then 192#64 else 144#64)+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    LinkedReplay (family base) auth s (parentTrace (onePhase second) s) (execute (onePhase second) s) ∧
      CopyFacts (execute (oneSetup second) s) (execute (onePhase second) s) 6 := by
  have setup := one_setup base s second live pc
  have value := one_materialized base s second live pc poolValid dstValid apart
  have pv : (⟨(execute (oneSetup second) s).regs.get .rcx,48⟩ : Region).Valid := by rw [setup.1]; exact poolValid
  have dv : (pointRegion ((execute (oneSetup second) s).regs.get .rdx)).Valid := by rw [setup.2.1]; exact dstValid
  have ap : (pointRegion ((execute (oneSetup second) s).regs.get .rdx)).Disjoint
      ⟨(execute (oneSetup second) s).regs.get .rcx,48⟩ := by rw [setup.1,setup.2.1]; exact apart
  have rd : ∀ i : Fin 6, ReadWord auth ((execute (oneSetup second) s).regs.get .rcx+BitVec.ofNat 64 (8 * (i.val : Nat))) := by
    simpa only [setup.1] using read
  have wr : ∀ i : Fin 6, WriteWord auth ((execute (oneSetup second) s).regs.get .rdx+BitVec.ofNat 64 (8 * (i.val : Nat))) := by
    simpa only [setup.2.1] using write
  have copyGrant := copy_one_grants (execute (oneSetup second) s) auth setup.2.2.2.2.2 pv dv ap rd wr 6 (by decide)
  have grant : DataGrants auth (onePhase second) s := by
    rw [onePhase,data_grants_append]
    refine ⟨?_,copyGrant⟩
    cases second <;> exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have running : (execute (onePhase second) s).ms = none := value.live
  constructor
  · cases second with
    | false => exact fragment_replay one_images.2.2.1 pc code authority grant running
    | true => exact fragment_replay one_images.2.2.2 pc code authority grant running
  · exact value

#print axioms one_phase_replay
end Crypto.BlsG1Mul.Standard.X86_64.ADX
