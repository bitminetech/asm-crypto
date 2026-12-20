import Proofs.BlsFastAggregateVerifyCached.ARMScreen

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}


structure ScanAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (fast : Bool) (a : State) : Prop
    extends LoopSite l msg dst base fast a where
  scanReads : BlsFpMul.ARM64.TableReads a.mem ((stack a).body+96#64)

variable (h : ScanAccess l msg dst base fast a) (g : ScanAccess l msg dst base fast b)

include h in
theorem ScanAccess.path (pc : s.pc = base+588#64)
    (r : Resident l msg fast a n 0 s) (data : SumState l (stack a) (memory a) keys c point (memory s)) :
    LinkedExecution (imageAt base) s (Scan.scanLog s) (Scan.tested s) ∧
    Screened l msg base fast a keys n c point (Scan.tested s) := by
  have rd : BlsFpMul.ARM64.TableReads s.mem (s.sp+96#64) := by
    rw [r.sp]
    exact ⟨data.effect.access.reads _ _ h.scanReads.first,
      data.effect.access.reads _ _ h.scanReads.second,
      data.effect.access.reads _ _ h.scanReads.third,
      data.effect.access.reads _ _ h.scanReads.fourth,
      data.effect.access.reads _ _ h.scanReads.fifth,
      data.effect.access.reads _ _ h.scanReads.sixth⟩
  exact ⟨Scan.path s pc (h.entry.image s data.effect) r.live rd,screen pc r data (Scan.result s rd)⟩

include h g in
theorem ScanAccess.pair (same : a.sp = b.sp) (left : Finished l msg base fast a keys (some point) c s)
    (other : Finished l msg base fast b keys (some point) d t) :
    ∃ e, List.length e = 13 ∧ LinkedExecution (imageAt base) s e (Scan.tested s) ∧
      LinkedExecution (imageAt base) t e (Scan.tested t) ∧
      (∃ n, Screened l msg base fast a keys n c point (Scan.tested s)) ∧
      (∃ m, Screened l msg base fast b keys m d point (Scan.tested t)) := by
  cases left with
  | sum pc r data =>
    cases other with
    | sum site f info =>
      obtain ⟨p,u⟩ := h.path pc r data
      obtain ⟨w,z⟩ := g.path site f info
      have sp : s.sp = t.sp := r.sp.trans ((by unfold stack;rw [same] : (stack a).body = (stack b).body).trans f.sp.symm)
      have eq : Scan.scanLog s = Scan.scanLog t := by
        rw [Scan.scanLog,Scan.scanLog,pc,site,sp,u.pc,z.pc]
      have len : (Scan.scanLog s).length = 13 := by rfl
      exact ⟨_,len,p,eq.symm ▸ w,⟨_,u⟩,⟨_,z⟩⟩

#print axioms ScanAccess.path
#print axioms ScanAccess.pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
