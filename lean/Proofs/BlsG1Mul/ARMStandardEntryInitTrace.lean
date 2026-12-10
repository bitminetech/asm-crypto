import Proofs.BlsG1Mul.ARMStandardEntryInitGrants

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.BlsG1Mul.ARM64 (one_public zero_public)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def entryInitCode : List Instr := oneCode 0xca2c#64 0 ++ oneCode 0xca08#64 48 ++ zeroCode 96

theorem entry_init_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (gs : EntryInitGrants s) (gt : EntryInitGrants t) :
    decodedEvents entryInitCode s = decodedEvents entryInitCode t := by
  have xS := one_frame s 0xca2c#64 0 gs.first
  have xT := one_frame t 0xca2c#64 0 gt.first
  have xPC : (entryInitX s).pc = (entryInitX t).pc := xS.2.2.trans ((congrArg (·+36#64) pc).trans xT.2.2.symm)
  have xSP : (entryInitX s).sp = (entryInitX t).sp := xS.1.trans (stack.trans xT.1.symm)
  have yS := one_frame (entryInitX s) 0xca08#64 48 gs.second
  have yT := one_frame (entryInitX t) 0xca08#64 48 gt.second
  have yPC : (entryInitY s).pc = (entryInitY t).pc := yS.2.2.trans ((congrArg (·+36#64) xPC).trans yT.2.2.symm)
  have ySP : (entryInitY s).sp = (entryInitY t).sp := yS.1.trans (xSP.trans yT.1.symm)
  have first := one_public 0xca2c#64 0 pc stack gs.first gt.first
  have second := one_public 0xca08#64 48 xPC xSP gs.second gt.second
  have third := zero_public 96 yPC ySP gs.zeros gt.zeros
  unfold entryInitCode
  repeat rw [Crypto.HMACSHA256.ARM64.decodedEvents_append]
  change (decodedEvents (oneCode 0xca2c#64 0) s ++ decodedEvents (oneCode 0xca08#64 48) (entryInitX s)) ++
      decodedEvents (zeroCode 96) (entryInitY s) =
    (decodedEvents (oneCode 0xca2c#64 0) t ++ decodedEvents (oneCode 0xca08#64 48) (entryInitX t)) ++
      decodedEvents (zeroCode 96) (entryInitY t)
  rw [first,second,third]


theorem entry_init_path {base : Word} {s : State}
    (pc : s.pc = base+44#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (gs : EntryInitGrants s) :
    LinkedExecution base s (decodedEvents entryInitCode s) (entryInitZ s) := by
  let x := entryInitX s
  let y := entryInitY s
  have frameX := one_frame s 0xca2c#64 0 gs.first
  have xPC : x.pc = base+80#64 := by change (runDecoded (oneCode 0xca2c#64 0) s).pc = _; rw [frameX.2.2,pc,BitVec.add_assoc]; rfl
  have pathX := one_replay one_sites.1 pc loaded live gs.first
  have frameY := one_frame x 0xca08#64 48 gs.second
  have yPC : y.pc = base+116#64 := by change (runDecoded (oneCode 0xca08#64 48) x).pc = _; rw [frameY.2.2,xPC,BitVec.add_assoc]; rfl
  have pathY := one_replay one_sites.2.1 xPC (pathX.keeps_code loaded) (frameX.2.1.trans live) gs.second
  have pathZ := zero_replay zero_sites.1 yPC ((pathX.append pathY).keeps_code loaded)
    (frameY.2.1.trans (frameX.2.1.trans live)) gs.zeros
  have path := (pathX.append pathY).append pathZ
  have events : decodedEvents entryInitCode s =
      (decodedEvents (oneCode 0xca2c#64 0) s ++ decodedEvents (oneCode 0xca08#64 48) x) ++
        decodedEvents (zeroCode 96) y := by
    unfold entryInitCode
    repeat rw [Crypto.HMACSHA256.ARM64.decodedEvents_append]
    rfl
  rw [events]
  exact path

#print axioms entry_init_public
#print axioms entry_init_path
end Crypto.BlsG1Mul.ARM64.Standard
