import Proofs.KzgBatchInverse.RISCVGates

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)



theorem jump_checked (entry : CPU) : checkFragment (imagesAt entry) .main 308 backJump = true := by
  change checkFragment (Crypto.RISCV64.Linked.Images.mk (Image := Part) (fun _ => Image.riscvInstructions)
    (fun _ => 0) (fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk)) .main 308 backJump = true
  decide +kernel

variable {c d : Context} {s t : CPU} {i : Nat}

theorem Cursor.increment_public (h : Cursor c i 170 s) (g : Cursor d i 170 t) (same : Public c d) :
    observations forwardStep s = observations forwardStep t ∧ (observations forwardStep s).length ≤ 2 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  rw [step_bytes.1]
  simp (config := {decide := true}) [observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem Cursor.increment (h : Cursor c i 170 s) :
    Passed c (i+1) 74 s (execute forwardStep s) (observations forwardStep s) := by
  have path : c.Path s (observations forwardStep s) (execute forwardStep s) :=
    embed_main (fragment_replay ((fragments c.entry).forwardStepOK) h.pc h.ready.main h.ready.exec
      (by rw [step_bytes.1];exact ⟨rfl,rfl,trivial⟩))
  have eq : (execute forwardStep s).mem = s.mem := by rw [(step_effect s).1];rfl
  refine ⟨path,⟨?_,h.active.same path eq,?_⟩,eq⟩
  · rw [(step_effect s).1]
    have sp := h.stack
    have out := h.dest
    have inp := h.source
    have cnt := h.count
    have idx := h.index
    constructor <;> simp (config := {decide := true}) [CPU.reg,CPU.put,BitVec.ofNat_add] at sp out inp cnt idx ⊢ <;> simp_all only
  · rw [(step_effect s).1]
    change s.pc - 96#64 = _
    rw [h.pc]
    bv_omega

theorem Cursor.repeatBack_public (h : Cursor c i 308 s) (g : Cursor d i 308 t) (same : Public c d) :
    observations backJump s = observations backJump t ∧ (observations backJump s).length ≤ 2 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  rw [step_bytes.2.1]
  simp (config := {decide := true}) [observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem Cursor.repeatBack (h : Cursor c i 308 s) :
    Passed c i 182 s (execute backJump s) (observations backJump s) := by
  have path : c.Path s (observations backJump s) (execute backJump s) :=
    embed_main (fragment_replay (jump_checked c.entry) h.pc h.ready.main h.ready.exec
      (by rw [step_bytes.2.1];exact ⟨rfl,trivial⟩))
  have eq : (execute backJump s).mem = s.mem := by rw [(step_effect s).2.1]
  refine ⟨path,⟨?_,h.active.same path eq,?_⟩,eq⟩
  · rw [(step_effect s).2.1]
    exact ⟨h.stack,h.dest,h.source,h.count,h.index⟩
  · rw [(step_effect s).2.1]
    change s.pc - 126#64 = _
    rw [h.pc]
    bv_omega

end Crypto.Kzg.BatchInverse.RISCV64
