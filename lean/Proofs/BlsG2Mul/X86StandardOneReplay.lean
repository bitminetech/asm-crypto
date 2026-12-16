import Proofs.BlsG1Mul.X86OneCopyGrants
import Proofs.BlsG2Mul.X86StandardOnePhase

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants data_grants_append execute_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
open Crypto.BlsG1Mul.Standard.X86_64 (CopyFacts copy_one_grants)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace InitSite

theorem one_phase_replay {base : Val} {auth : Authority} (s : Cpu) (k : InitSite) (second : Bool)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (k.pos second))
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (poolValid : (⟨oneLiteral base,48⟩ : Region).Valid)
    (dstValid : (pointRegion (s.regs.get .rsp + (k.slot second))).Valid)
    (apart : (pointRegion (s.regs.get .rsp + (k.slot second))).Disjoint ⟨oneLiteral base,48⟩)
    (read : ∀ i : Fin 6, ReadWord auth (oneLiteral base+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (write : ∀ i : Fin 6, WriteWord auth (s.regs.get .rsp+(k.slot second)+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    LinkedReplay (family base) auth s (parentTrace (k.onePhase second) s) (execute (k.onePhase second) s) ∧
      CopyFacts (execute (k.oneSetup second) s) (execute (k.onePhase second) s) 6 := by
  have setup := one_setup base s k second live pc
  have value := one_materialized base s k second live pc poolValid dstValid apart
  have pv : (⟨(execute (k.oneSetup second) s).regs.get .rcx,48⟩ : Region).Valid := by rw [setup.1]; exact poolValid
  have dv : (pointRegion ((execute (k.oneSetup second) s).regs.get .rdx)).Valid := by rw [setup.2.1]; exact dstValid
  have ap : (pointRegion ((execute (k.oneSetup second) s).regs.get .rdx)).Disjoint
      ⟨(execute (k.oneSetup second) s).regs.get .rcx,48⟩ := by rw [setup.1,setup.2.1]; exact apart
  have rd : ∀ i : Fin 6, ReadWord auth ((execute (k.oneSetup second) s).regs.get .rcx+BitVec.ofNat 64 (8 * (i.val : Nat))) := by
    simpa only [setup.1] using read
  have wr : ∀ i : Fin 6, WriteWord auth ((execute (k.oneSetup second) s).regs.get .rdx+BitVec.ofNat 64 (8 * (i.val : Nat))) := by
    simpa only [setup.2.1] using write
  have copyGrant := copy_one_grants (execute (k.oneSetup second) s) auth setup.2.2.2.2.2 pv dv ap rd wr 6 (by decide)
  have grant : DataGrants auth (k.onePhase second) s := by
    rw [onePhase,data_grants_append]
    refine ⟨?_,copyGrant⟩
    cases k <;> cases second <;> exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have running : (execute (k.onePhase second) s).ms = none := value.live
  constructor
  · exact fragment_replay (k.one_images second) pc code authority grant running
  · exact value

#print axioms one_phase_replay
end InitSite
end Crypto.BlsG2Mul.Standard.X86_64
