import Proofs.BlsFastAggregateVerifyCached.X86ADXAddImage
import Proofs.BlsFastAggregateVerifyCached.X86Added
import Proofs.BlsFastAggregateVerifyCached.X86ChildReturn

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


namespace ADX

open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.BlsG1Double (pointRegion onCurve)
open Crypto.BlsAggregateKeys (Operands exact_point)
open Crypto.BlsG1AddAffine (inputRegion)
open Crypto.BlsG1AddAffine.X86_64.ADX (layout stackRegion)
open Crypto.BlsG1AddAffine.X86_64.ADX.Ambient (Call)
variable {q : G1 Fp} (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (curve : onCurve point) (ok : G1.keyValidatePoint (keys i) = .ok q)
  (z : Adding l msg base true a n i j keys c point q s t)

open Crypto.BlsG1AddAffine.X86_64.ADX (SamePublic scopeAt traceBound)
open Crypto.BlsG1AddAffine.X86_64.ADX.Ambient (NativeRun paired_native)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

include z curve ok in
theorem add_same {x y : Cpu} (other : Adding l msg base true b n i j keys d point q x y)
    (same : a.regs.get .rsp = b.regs.get .rsp) : SamePublic t y := by
  have eq : stack a = stack b := by simp only [stack,same]
  have sp := z.childStack.trans ((congrArg Stack.child eq).trans other.childStack.symm)
  have first := z.first.trans ((congrArg Stack.body eq).trans other.first.symm)
  have second := z.second.trans other.second.symm
  have dest := z.output.trans ((congrArg (fun k => (temporary k).base) eq).trans other.output.symm)
  have lops := add_operands curve ok z
  have rops := add_operands curve ok other
  have fst := (exact_point lops.first).trans (exact_point rops.first).symm
  have snd := lops.second.trans rops.second.symm

  exact ⟨z.entry.pc.trans other.entry.pc.symm,sp,first,fst,snd,second,dest,
    (entered_link z.entry).trans (entered_link other.entry).symm⟩

include v hi curve ok in
theorem add_after {call : Call (adder base)} {u : Cpu} {events}
    (pre : Adding l msg base true a n i j keys c point q s call.cpu) (walk : NativeRun call events u) :
    Added l msg base a n i j keys c point q u := by
  have r := walk.result
  have areas := add_layout v hi pre
  have value := r.value.trans (add_operands curve ok pre).sum
  rw [areas.out] at value
  have child : Child (stack a) (memory call.cpu) (memory u) := by
    apply Child.of_depth (len := 1288) (by change 1288 ≤ 3768;decide) v.room (byte_retained _ _)
    intro p away outside
    change some (none,u.mem.read p) = some (none,call.cpu.mem.read p)
    rw [walk.frame p]
    intro hit
    rcases hit with hit | hit
    · rw [areas.out] at hit
      exact outside hit
    · rw [stackRegion,pre.childStack] at hit
      exact away hit

  exact ⟨r.pc.trans (entered_link pre.entry),
    pre.resident.child v pre.entry ⟨r.stack,r.pc,r.saved,r.live⟩ r.platform pre.saved child,
    child.preserve v pre.data,value⟩

include v hi curve ok z in
theorem add_pair {x y : Cpu} (w : Space l (stack b) msg dst)
    (other : Adding l msg base true b n i j keys d point q x y)
    (same : a.regs.get .rsp = b.regs.get .rsp)
    (aligned : (a.regs.get .rsp).toNat % 16 = 8) (code : canonical (base+882#64) = true)
    (lhs : AddImage (adder base) auth t)
    (rhs : AddImage (adder base) right y) :
    ∃ e u f, e.length ≤ traceBound ∧
      LinkedReplay (Crypto.BlsG1AddAffine.X86_64.ADX.family (adder base)) auth t e u ∧
      LinkedReplay (Crypto.BlsG1AddAffine.X86_64.ADX.family (adder base)) right y e f ∧
      Added l msg base a n i j keys c point q u ∧
      Added l msg base b n i j keys d point q f := by
  obtain ⟨left,hx,ha⟩ := add_call v hi curve ok z aligned code lhs
  obtain ⟨second,hy,hb⟩ := add_call w hi curve ok other (by rw [← same];exact aligned) code rhs
  subst t y auth right
  obtain ⟨u,f,e,m,r,len⟩ := paired_native left second (add_same curve ok z other same)
  exact ⟨e,u,f,len,m.path,r.path,add_after v hi curve ok z m,add_after w hi curve ok other r⟩

end ADX

#print axioms ADX.add_same
#print axioms ADX.add_after
#print axioms ADX.add_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
