import Proofs.BlsG1Mul.ARMStandardFinishGrants

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.BlsG1Mul.ARM64 (one_public zero_public)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def finishInitCode : List Instr := oneCode 0xc91c#64 144 ++ oneCode 0xc8f8#64 192 ++ zeroCode 240

theorem finish_init_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (gs : FinishGrants s) (gt : FinishGrants t) :
    decodedEvents finishInitCode s = decodedEvents finishInitCode t := by
  have xS := one_frame s 0xc91c#64 144 gs.first
  have xT := one_frame t 0xc91c#64 144 gt.first
  have xPC : (finishInitX s).pc = (finishInitX t).pc := xS.2.2.trans ((congrArg (·+36#64) pc).trans xT.2.2.symm)
  have xSP : (finishInitX s).sp = (finishInitX t).sp := xS.1.trans (stack.trans xT.1.symm)
  have yS := one_frame (finishInitX s) 0xc8f8#64 192 gs.second
  have yT := one_frame (finishInitX t) 0xc8f8#64 192 gt.second
  have yPC : (finishInitY s).pc = (finishInitY t).pc := yS.2.2.trans ((congrArg (·+36#64) xPC).trans yT.2.2.symm)
  have ySP : (finishInitY s).sp = (finishInitY t).sp := yS.1.trans (xSP.trans yT.1.symm)
  have first := one_public 0xc91c#64 144 pc stack gs.first gt.first
  have second := one_public 0xc8f8#64 192 xPC xSP gs.second gt.second
  have third := zero_public 240 yPC ySP gs.zeros gt.zeros
  unfold finishInitCode
  repeat rw [Crypto.HMACSHA256.ARM64.decodedEvents_append]
  change (decodedEvents (oneCode 0xc91c#64 144) s ++ decodedEvents (oneCode 0xc8f8#64 192) (finishInitX s)) ++
      decodedEvents (zeroCode 240) (finishInitY s) =
    (decodedEvents (oneCode 0xc91c#64 144) t ++ decodedEvents (oneCode 0xc8f8#64 192) (finishInitX t)) ++
      decodedEvents (zeroCode 240) (finishInitY t)
  rw [first,second,third]


theorem finish_init_path {base : Word} {s : State}
    (pc : s.pc = base+316#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (gs : FinishGrants s) :
    LinkedExecution base s (decodedEvents finishInitCode s) (finishInitZ s) := by
  let x := finishInitX s
  let y := finishInitY s
  have frameX := one_frame s 0xc91c#64 144 gs.first
  have xPC : x.pc = base+352#64 := by change (runDecoded (oneCode 0xc91c#64 144) s).pc = _; rw [frameX.2.2,pc,BitVec.add_assoc]; rfl
  have pathX := one_replay one_sites.2.2.2.2.1 pc loaded live gs.first
  have frameY := one_frame x 0xc8f8#64 192 gs.second
  have yPC : y.pc = base+388#64 := by change (runDecoded (oneCode 0xc8f8#64 192) x).pc = _; rw [frameY.2.2,xPC,BitVec.add_assoc]; rfl
  have pathY := one_replay one_sites.2.2.2.2.2 xPC (pathX.keeps_code loaded) (frameX.2.1.trans live) gs.second
  have pathZ := zero_replay zero_sites.2.2 yPC ((pathX.append pathY).keeps_code loaded)
    (frameY.2.1.trans (frameX.2.1.trans live)) gs.zeros
  have path := (pathX.append pathY).append pathZ
  have events : decodedEvents finishInitCode s =
      (decodedEvents (oneCode 0xc91c#64 144) s ++ decodedEvents (oneCode 0xc8f8#64 192) x) ++
        decodedEvents (zeroCode 240) y := by
    unfold finishInitCode
    repeat rw [Crypto.HMACSHA256.ARM64.decodedEvents_append]
    rfl
  rw [events]
  exact path

#print axioms finish_init_public
#print axioms finish_init_path
end Crypto.BlsG1Mul.ARM64.Standard
