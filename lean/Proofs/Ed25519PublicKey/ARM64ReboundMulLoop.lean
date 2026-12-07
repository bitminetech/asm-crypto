import Proofs.Ed25519PublicKey.ARM64ReboundMulStart
import Proofs.Ed25519PublicKey.ARM64CallerMulLoop

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Reference.SHA512Block (Word)

structure RootPointMemory (base : Word) (s expanded : Arm64.State) : Prop where
  stackSpace : 1504 ≤ s.sp.toNat
  stackAligned : s.sp &&& 15#64 = 0#64
  grants : PointStartGrants (rootMultiplyEntry expanded)
  stack : PointStackGrants s.sp s
  scalar : ∀ i : Fin 32, s.mem.canRead (s.sp - 288#64 + BitVec.ofNat 64 i.val) 1 = true
  code : (pointMulProgram (base + 2384#64)).CodeLoaded s.mem
  double : LinkedPointFieldImages .doubling (base + 2384#64 + 1008#64) s
  add : LinkedPointFieldImages .addition (base + 2384#64 + 448#64) s
  coefficient : ∀ j : Fin 4, s.mem.canRead ((base + 2384#64 + 448#64) + 3096#64 + BitVec.ofNat 64 (j.val * 8)) 8 = true

structure ReboundMulStart (base : Word) (s expanded : Arm64.State) : Prop where
  entry : MulEntryPlacement (base + 2384#64) (rootMultiplyEntry expanded)
  path : LinkedPath s (mulEntered (rootMultiplyEntry expanded))
  loop : MulRoundCaller s.sp (base + 2384#64) (mulEntered (rootMultiplyEntry expanded))
  counter : (mulEntered (rootMultiplyEntry expanded)).readReg64 .x21 = 255#64
  output : (mulEntered (rootMultiplyEntry expanded)).readReg64 .x19 = s.sp - 224#64

private theorem mulIndexPC (u : Arm64.State) :
    (runDecoded mulIndexCode u).pc = u.pc + 4#64 := by
  simp [mulIndexCode, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg64,
    Arm64.State.writeReg, Arm64.State.advancePC]

private theorem multiplierIndex (s : Arm64.State) (base : Word) (pc : (mulNeutral s).pc = base + 204#64) :
    (mulEntered s).pc = base + 208#64 := by
  unfold mulEntered
  exact (mulIndexPC (mulNeutral s)).trans
    ((congrArg (fun p : Word => p + 4#64) pc).trans (BitVec.add_assoc base 204#64 4#64))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem reboundMul_start {base : Word} {s expanded : Arm64.State} {seed : Vector UInt8 32}
    (point : PointStart base s expanded seed) (memory : RootPointMemory base s expanded) :
    ReboundMulStart base s expanded := by
  let m := rootMultiplyEntry expanded
  have grant := memory.grants
  have place := reboundPointMul_entry point memory.code grant
  have through := point.path.trans (mulEntry_replays (base + 2384#64) m place).linked
  obtain ⟨_, ran⟩ := through
  have layout := mulEntered_geometry m grant.frame grant.table grant.neutral
  have stack : (mulEntered m).sp = s.sp - 768#64 := by
    rw [layout.1, point.stack, BitVec.sub_sub]
    rfl
  have scalar {i : Fin 32} :
      (mulEntered m).mem.canRead ((mulEntered m).readReg64 .x20 + BitVec.ofNat 64 i.val) 1 = true := by
    have args := pointArguments expanded
    have pointer : m.readReg64 .x1 = s.sp - 288#64 := args.2.1.trans (args.2.2.2.2.1.symm.trans point.stack)
    rw [layout.2.2, pointer]
    exact ran.keepsReadable _ _ (memory.scalar i)
  have output : (mulEntered m).readReg64 .x19 = s.sp - 224#64 := by
    rw [layout.2.1, point.output]
    rw [show 288#64 = 224#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have rights : PointStackGrants s.sp (mulEntered m) :=
    fun off fits => ⟨ran.keepsReadable _ _ (memory.stack off fits).1, ran.keepsWritable _ _ (memory.stack off fits).2⟩
  have ready : MulRoundCaller s.sp (base + 2384#64) (mulEntered m) :=
    ⟨multiplierIndex m _ place.neutralPC, place.enteredLive, stack, memory.stackSpace, memory.stackAligned,
      rights, ran.keepsCode memory.code, memory.double.transport ⟨_, ran⟩, memory.add.transport ⟨_, ran⟩,
      fun j => ran.keepsReadable _ _ (memory.coefficient j), fun _ => scalar⟩
  exact ⟨place, ⟨_, ran⟩, ready, (mulIndex_effect (mulNeutral m)).2.2.1, output⟩

theorem reboundMul_rounds {base : Word} {s expanded : Arm64.State}
    (start : ReboundMulStart base s expanded) :
    CallerMulPrefix s.sp (base + 2384#64) (rootMultiplyEntry expanded) 256 :=
  mulPrefix_fromEntry start.loop start.counter 256 (by decide)

end Crypto.Ed25519.PublicKey.ARM64.Rebound
