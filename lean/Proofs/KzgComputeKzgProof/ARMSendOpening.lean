import Proofs.KzgComputeKzgProof.ARMCallPaths
import Proofs.KzgComputeKzgProof.ARMOpeningMap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeKzgProof.ARM64

open Crypto.HMACSHA256 (regionSlice)

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)

theorem send_opening {base : Word} {s u : State} {n : Nat}
    (pc : u.pc = base + 116#64) (stack : u.sp = localStack s)
    (live : u.status = .Running)
    (setup : u.readReg64 .x19 = (buffers s n).settings)
    (dest : u.readReg64 .x23 = (buffers s n).dest)
    (poly : u.readReg64 .x25 = (buffers s n).poly.base)
    (y : u.readReg64 .x24 = (buffers s n).y)
    (scalar : u.readReg64 .x26 = (buffers s n).scalar.base) :
    let v := runDecoded (prepareOpening ++ [openingCall]) u
    OpeningArgs base s v n ∧ v.sp = localStack s ∧ v.status = .Running ∧
    v.mem = u.mem ∧ v.readReg64 .lr = base + 144#64 ∧
    v.readReg64 .x23 = (buffers s n).dest ∧
    v.readReg64 .x24 = (buffers s n).y ∧
    v.readReg64 .x26 = (buffers s n).scalar.base := by
  dsimp only
  rw [run_append,prepare_opening_effect u]
  have site : (openingReady u).pc = base + BitVec.ofNat 64 arm64OpeningCall := by
    change u.pc + 24#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [runDecoded,List.foldl_cons,List.foldl_nil,openingCall,direct_bl]
  rw [site]
  have target : base + BitVec.ofNat 64 arm64OpeningCall + BitVec.ofInt 64
      (arm64OpeningDelta - arm64OpeningCall) = openingBase base := by
    rw [BitVec.add_assoc]
    rfl
  rw [target]
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x19,Reg.x21,Reg.x23,Reg.x24,Reg.x25,Reg.x26] at setup dest poly y scalar
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.setPC,State.setMem,
    RegFile.write,RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.lr,
    live,openingReady,pc,stack,setup,dest,poly,y,scalar,BitVec.add_assoc]
  all_goals try simp only [buffers,Buffers.encoded,Buffers.poly,Buffers.scalar,Buffers.answer,Buffers.value,Buffers.arena,Buffers.scratch,
    Buffers.point,Buffers.output,regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ComputeKzgProof.ARM64
