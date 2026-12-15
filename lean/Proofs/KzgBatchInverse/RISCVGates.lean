import Proofs.KzgBatchInverse.RISCVGate
import Proofs.KzgBatchInverse.RISCVCallTrace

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


structure Passed (c : Context) (i off : Nat) (s t : CPU) (es : List (List Access)) : Prop where
  path : c.Path s es t
  regs : Cursor c i off t
  mem : view t = view s

variable {c d : Context} {s t : CPU} {i : Nat}

theorem Cursor.front_public (h : Cursor c i 74 s) (g : Cursor d i 74 t) (same : Public c d) :
    observations gate s = observations gate t ∧ (observations gate s).length ≤ 2 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  rw [gate_bytes.1]
  simp [observations,Op.accesses,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,pc]

theorem Cursor.front_step (h : Cursor c i 74 s) :
    Passed c i (if s.reg 20#5 < s.reg 19#5 then 78 else 174) s (execute gate s) (observations gate s) := by
  have path : c.Path s (observations gate s) (execute gate s) :=
    embed_main (fragment_replay (fragments c.entry).gateOK h.pc h.ready.main h.ready.exec
      (by rw [gate_bytes.1];exact ⟨rfl,trivial⟩))
  have eq : (execute gate s).mem = s.mem := by rw [end_effect];rfl
  have active := h.active.same path eq
  refine ⟨path,⟨?_,active,?_⟩,eq⟩
  · rw [end_effect]
    exact ⟨h.stack,h.dest,h.source,h.count,h.index⟩
  · rw [end_effect]
    simp only [CPU.advance,h.pc,BitVec.add_assoc]
    split <;> rfl

theorem Cursor.front_more (h : Cursor c i 74 s) (hi : i < c.req.count) :
    Passed c i 78 s (execute gate s) (observations gate s) := by
  simpa only [if_pos (h.before hi)] using h.front_step

theorem Cursor.front_end (h : Cursor c i 74 s) (hi : i = c.req.count) :
    Passed c i 174 s (execute gate s) (observations gate s) := by
  simpa only [if_neg (h.boundary hi)] using h.front_step

theorem Cursor.back_public (h : Cursor c i 182 s) (g : Cursor d i 182 t) (same : Public c d) :
    observations backGate s = observations backGate t ∧ (observations backGate s).length ≤ 2 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  rw [gate_bytes.2]
  simp [observations,Op.accesses,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,pc]

theorem Cursor.back_step (h : Cursor c i 182 s) :
    Passed c i (if s.reg 20#5 = 0#64 then 310 else 186) s (execute backGate s) (observations backGate s) := by
  have path : c.Path s (observations backGate s) (execute backGate s) :=
    embed_main (fragment_replay (fragments c.entry).backGateOK h.pc h.ready.main h.ready.exec
      (by rw [gate_bytes.2];exact ⟨rfl,trivial⟩))
  have eq : (execute backGate s).mem = s.mem := by rw [back_effect];rfl
  have active := h.active.same path eq
  refine ⟨path,⟨?_,active,?_⟩,eq⟩
  · rw [back_effect]
    exact ⟨h.stack,h.dest,h.source,h.count,h.index⟩
  · rw [back_effect]
    simp only [CPU.advance,h.pc,BitVec.add_assoc]
    split <;> rfl

theorem Cursor.back_more (h : Cursor c (i+1) 182 s) (hi : i < c.req.count) :
    Passed c (i+1) 186 s (execute backGate s) (observations backGate s) := by
  simpa only [if_neg (h.nonempty hi)] using h.back_step

theorem Cursor.back_end (h : Cursor c 0 182 s) :
    Passed c 0 310 s (execute backGate s) (observations backGate s) := by
  have zero : s.reg 20#5 = 0#64 := h.index
  simpa only [if_pos zero] using h.back_step

end Crypto.Kzg.BatchInverse.RISCV64
