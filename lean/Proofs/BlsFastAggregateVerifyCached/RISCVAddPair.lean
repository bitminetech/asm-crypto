import Proofs.BlsFastAggregateVerifyCached.RISCVAddSite

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.BlsG1Double (pointRegion onCurve)
open Crypto.BlsAggregateKeys (Operands exact_point)
open Crypto.BlsG1AddAffine (inputRegion)
open Crypto.BlsG1AddAffine.RISCV64 (layout stackRegion)
open Crypto.BlsG1AddAffine.RISCV64.Ambient (Call)
variable {q : G1 Fp} (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (curve : onCurve point) (ok : G1.keyValidatePoint (keys i) = .ok q)
  (z : Adding l msg base a n i j keys c point q s t)

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine RAMWindow)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient Included Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsG1AddAffine.RISCV64 (scopeAt SamePublic traceBound SailPlacement extent)
open Crypto.BlsG1AddAffine.RISCV64.Ambient (Result SailExecution paired_scheduled)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun Path)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside key_retained key_resumed)
open Crypto.BlsG1Double (point_value)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside words_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {sc : BorrowScope} {ctx : Ambient sc} {tick : Nat} {ma mb : Machine} {x y u : CPU}
  {e : Trace}

include z v hi curve ok in
theorem add_after {call : Call (adder base)}
    (live : Live sc ma t call.cpu) (img : AddSite (adder base) sc call.cpu)
    (run : SailExecution call (addEnvironment call ctx tick live img) e y)
    (r : Result call y)
    (rights : ∀ j ∈ e, ∀ a ∈ j, Crypto.Baseline.CallAccess (scopeAt call.cpu) (memoryEvent a)) :
    ∃ mb u, KeyStep ctx tick ma call.cpu e mb u y ∧ Added l msg base a n i j keys c point q u := by
  obtain ⟨m,ops,state,sys⟩ := run
  have walk : Path (scopeAt call.cpu) (nested ctx img.included tick).schedule 0 ma call.cpu e m y :=
    ⟨by simpa only [List.append_nil] using (NativeRun.segment .aes ops (.nil ..)),state,sys,rights⟩
  obtain ⟨path,next,grants⟩ := key_resumed img.included live walk
  let u := keyAfter (scopeAt call.cpu) t y
  refine ⟨m,u,⟨path,next,walk.system,grants⟩,?_⟩
  have reg (j : Crypto.RISCV64.Reg) : call.cpu.reg j = t.reg j := by simp only [CPU.reg,live.agree.registers]
  have areas := add_layout v hi z
  obtain ⟨ly,st,link,_⟩ := add_regs live.agree
  have output := congrArg BlsG1AddAffine.Layout.destination ly |>.trans areas.out
  have child : Child (stack a) (memory t) (memory u) := by
    apply Child.of_depth (len := 1408) (by change 1408 ≤ 4080;decide) v.room
      (key_retained img.included live.agree walk.run)
    intro p away outside
    apply key_outside
    intro hit
    rcases hit with h|h
    · rw [output] at h
      exact outside h
    · rw [st,stackRegion,show t.reg 2 = _ from z.childStack] at h
      exact away h
  have data := child.preserve v z.data
  have keep := child.saved v z.saved (off := 288) (len := 112) (by decide) rfl
  have res := z.resident
  have current : Resident l msg a (n+1) j u := by
    refine ⟨?_,r.caller.sp.trans ((reg _).trans (z.entry.stack.trans res.sp)),fun p h => (keep p h).trans (res.saved p h),?_,?_⟩
    · exact ⟨(r.caller.saved 2).trans ((reg _).trans (z.entry.r9.trans res.regs.key)),
      (r.caller.saved 3).trans ((reg _).trans (z.entry.r18.trans res.regs.cursor)),
      (r.caller.saved 4).trans ((reg _).trans (z.entry.r19.trans res.regs.cache)),
      (r.caller.saved 5).trans ((reg _).trans (z.entry.r20.trans res.regs.message)),
      (r.caller.saved 6).trans ((reg _).trans (z.entry.r21.trans res.regs.signature)),
      (r.caller.saved 7).trans ((reg _).trans (z.entry.r22.trans res.regs.work)),
      (r.caller.saved 8).trans ((reg _).trans (z.entry.r23.trans res.regs.output)),
      (r.caller.saved 9).trans ((reg _).trans (z.entry.r24.trans res.regs.remaining))⟩
    · exact r.platform.1.trans ((reg _).trans (z.entry.r3.trans res.fixed.gp))
    · exact r.platform.2.trans ((reg _).trans (z.entry.r4.trans res.fixed.tp))

  refine ⟨r.caller.pc.trans (link.trans z.entry.link),current,data,?_⟩
  have value := r.value.trans (add_inputs v hi curve ok z live.agree img).sum
  rw [output] at value
  have keep : Unchanged y.mem u.mem (temporary (stack a)) := by
    intro ptr inside
    exact key_inside t y ptr (show (scopeAt call.cpu).exclusive ptr from
      .inl (by rw [output];exact inside))
  change BlsG1Double.pointValue u.mem _ = _
  rw [point_value,BlsCoreVerify.keep_g1 (p := (temporary (stack a)).base) v.temp.1 keep,← point_value]
  exact value

include v hi curve ok z in
theorem add_pair {s' t' x' : CPU} {ma' : Machine} (right : Ambient sc)
    (w : Space l (stack b) msg dst)
    (other : Adding l msg base b n i j keys d point q s' t')
    (live : Live sc ma t x) (live' : Live sc ma' t' x')
    (img : AddSite (adder base) sc x) (img' : AddSite (adder base) sc x')
    (aligned : (a.reg 2#5).toNat % 16 = 0) (same : a.reg 2#5 = b.reg 2#5)
    (env : Ambient sc) (startTick rightTick : Nat) :
    ∃ e mb mb' u u' y y', List.length e ≤ traceBound ∧
      KeyStep env startTick ma x e mb u y ∧ KeyStep right rightTick ma' x' e mb' u' y' ∧
      Added l msg base a n i j keys c point q u ∧
      Added l msg base b n i j keys d point q u' := by
  obtain ⟨lhs,hx⟩ := add_call v hi curve ok z live.agree img aligned
  obtain ⟨rhs,hy⟩ := add_call w hi curve ok other live'.agree img' (by rw [← same];exact aligned)
  subst x x'
  have eq : stack a = stack b := by simp only [stack,same]
  have sp := z.childStack.trans ((congrArg Stack.child eq).trans other.childStack.symm)
  have first := z.first.trans ((congrArg Stack.body eq).trans other.first.symm)
  have second := z.second.trans other.second.symm
  have dest := z.output.trans ((congrArg (fun k => (temporary k).base) eq).trans other.output.symm)
  have lops := add_inputs v hi curve ok z live.agree img
  have rops := add_inputs w hi curve ok other live'.agree img'
  have reg (j : Crypto.RISCV64.Reg) : lhs.cpu.reg j = t.reg j := by simp only [CPU.reg,live.agree.registers]
  have reg' (j : Crypto.RISCV64.Reg) : t'.reg j = rhs.cpu.reg j := by simp only [CPU.reg,live'.agree.registers]
  have pub : SamePublic lhs.cpu rhs.cpu :=
    ⟨lhs.pc.trans rhs.pc.symm,(reg _).trans (sp.trans (reg' _)),(reg _).trans (first.trans (reg' _)),
      (exact_point lops.first).trans (exact_point rops.first).symm,lops.second.trans rops.second.symm,
      (reg _).trans (second.trans (reg' _)),(reg _).trans (dest.trans (reg' _)),
      (reg _).trans (z.entry.link.trans (other.entry.link.symm.trans (reg' _)))⟩
  obtain ⟨y,y',e,p,r,m,f,len,grants,grants'⟩ := paired_scheduled lhs rhs
    (addEnvironment lhs env startTick live img) (addEnvironment rhs right rightTick live' img') pub
  obtain ⟨_,_,path,res⟩ := add_after v hi curve ok z live img p m grants
  obtain ⟨_,_,path',res'⟩ := add_after w hi curve ok other live' img' r f grants'
  exact ⟨e,_,_,_,_,y,y',len,path,path',res,res'⟩

#print axioms add_after
#print axioms add_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
