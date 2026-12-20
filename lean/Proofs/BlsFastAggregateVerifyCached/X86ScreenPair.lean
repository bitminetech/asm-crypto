import Proofs.BlsFastAggregateVerifyCached.X86Screen

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}


structure ScanAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop
    extends LoopSite l msg dst base fast auth a where
  scanReads : Scan.Reads auth (stack a).body

variable (h : ScanAccess l msg dst base fast auth a) (g : ScanAccess l msg dst base fast right b)

include h in
theorem ScanAccess.path (pc : s.rip = base+916#64)
    (r : Resident l msg a n 0 s) (data : SumState l (stack a) (memory a) keys c point (memory s)) :
    Traverse fast base auth s (Scan.scanLog s) (Scan.tested s) ∧
    Screened l msg base a keys n c point (Scan.tested s) := by
  have can : canonical (s.rip+90#64) = true := by
    rw [pc,BitVec.add_assoc]
    exact h.targets.2.2
  exact ⟨.wrapper (Scan.path s pc (h.entry.image s data.effect) h.entry.code r.live
    (by rw [r.sp];exact h.scanReads) can),screen pc r data (Scan.result s r.live can)⟩

include h g in
theorem ScanAccess.pair (same : a.regs.get .rsp = b.regs.get .rsp) (left : Finished l msg base a keys (some point) c s)
    (other : Finished l msg base b keys (some point) d t) :
    ∃ e, List.length e = 16 ∧ Traverse fast base auth s e (Scan.tested s) ∧
      Traverse fast base right t e (Scan.tested t) ∧
      (∃ n, Screened l msg base a keys n c point (Scan.tested s)) ∧
      (∃ m, Screened l msg base b keys m d point (Scan.tested t)) := by
  cases left with
  | sum pc r data =>
    cases other with
    | sum site f info =>
      obtain ⟨p,u⟩ := h.path pc r data
      obtain ⟨w,z⟩ := g.path site f info
      have sp : s.regs.get .rsp = t.regs.get .rsp := r.sp.trans ((by unfold stack;rw [same] : (stack a).body = (stack b).body).trans f.sp.symm)
      have eq : Scan.scanLog s = Scan.scanLog t := by
        rw [Scan.scanLog,Scan.scanLog,pc,site,sp]
      have len : (Scan.scanLog s).length = 16 := by rfl
      exact ⟨_,len,p,eq.symm ▸ w,⟨_,u⟩,⟨_,z⟩⟩

#print axioms ScanAccess.path
#print axioms ScanAccess.pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
