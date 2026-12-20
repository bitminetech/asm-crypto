import Proofs.BlsFastAggregateVerifyCached.RISCVKeyReturn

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
variable {keys : KeyTable} {c d : Cache} {n i : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient Included Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsKeyValidatePoint.RISCV64 (scopeAt fullStack callerInput callerOutput Resources Path)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (ValidationImage keyAfter key_inside key_outside
  key_retained key_resumed Scheduled Allowed)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {sc : BorrowScope} {ctx : Ambient sc} {j tick : Nat} {ma mb : Machine} {x y u : CPU}
  {e : Trace} (v : Space l (stack a) msg dst)
  (z : Validating l msg base a n i j keys c point s t)
  (hi : l.table.reads i) (agree : BorrowAgreement sc.protected t x)

open Crypto.RISCV64.SailPort (SystemRegistersAgree)

/-- The validator consumes exactly the next segment of the caller's schedule.
    Its returned machine agrees with the caller's view of protected memory. -/
structure KeyStep (ctx : Ambient sc) (tick : Nat) (ma : Machine) (x : CPU)
    (e : Trace) (mb : Machine) (u y : CPU) : Prop where
  run : Scheduled ctx tick ma x (nativeEvents e) mb y
  live : Live sc mb u y
  system : SystemRegistersAgree ma mb
  allowed : Allowed sc (nativeEvents e)

include z v hi in
theorem Validating.pair {s' t' x' : CPU} {ma' : Machine} (right : Ambient sc)
    (w : Space l (stack b) msg dst)
    (other : Validating l msg base b n i j keys d point s' t')
    (live : Live sc ma t x) (live' : Live sc ma' t' x')
    (img : ValidationImage (validator base) sc x) (img' : ValidationImage (validator base) sc x')
    (aligned : (a.reg 2#5).toNat % 16 = 0) (same : a.reg 2#5 = b.reg 2#5)
    (env : Ambient sc) (startTick rightTick : Nat) :
    ∃ e mb mb' u u' y y', List.length e ≤ BlsKeyValidatePoint.RISCV64.instructionBound ∧
      KeyStep env startTick ma x e mb u y ∧ KeyStep right rightTick ma' x' e mb' u' y' ∧
      Validated l msg base a n i j keys c point u ∧
      Validated l msg base b n i j keys d point u' := by
  have p := z.resources v hi live.agree img aligned env
  have q := other.resources w hi live'.agree img' (by rw [← same];exact aligned) right
  obtain ⟨pc,sp,src,out,link⟩ := z.inputs live.agree
  obtain ⟨pc',sp',src',out',link'⟩ := other.inputs live'.agree
  have eq : stack a = stack b := by simp only [stack,same]
  have pub : BlsG1Uncompress.RISCV64.SamePublic x x' :=
    ⟨sp.trans ((congrArg Stack.child eq).trans sp'.symm),src.trans src'.symm,
      out.trans ((congrArg (fun k => (temporary k).base) eq).trans out'.symm),link.trans link'.symm,
      (z.public_key v hi live.agree img).trans (other.public_key w hi live'.agree img').symm⟩
  obtain ⟨events,m,m',u,u',count,run,run',r,r'⟩ :=
    BlsKeyValidatePoint.RISCV64.retire_pair
      (envS := (nested env img.included startTick).schedule)
      (envT := (nested right img'.included rightTick).schedule)
      pc pc' p q pub live.board live'.board live.state live'.state
  obtain ⟨path,next,grants⟩ := key_resumed img.included live run
  obtain ⟨path',next',grants'⟩ := key_resumed img'.included live' run'
  exact ⟨events,m,m',_,_,u,u',count,⟨path,next,run.system,grants⟩,⟨path',next',run'.system,grants'⟩,
    z.after v hi img live run r,other.after w hi img' live' run' r'⟩

#print axioms Validating.pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
