import Proofs.KzgBatchInverse.RISCVCuts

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




variable {c d : Context} {s t : CPU} {i : Nat}

theorem Cursor.findFront_public (h : Cursor c i 78 s) (g : Cursor d i 78 t) (same : Public c d) :
    observations addresses s = observations addresses t ∧ (observations addresses s).length ≤ 4 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  simp (config := {decide := true}) [addresses,observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]


theorem Cursor.findFront (h : Cursor c i 78 s) :
    Passed c i 88 s (execute addresses s) (observations addresses s) ∧
    Addressed c i (execute addresses s) := by
  have eff := address_effect s
  have path : c.Path s (observations addresses s) (execute addresses s) :=
    embed_main (fragment_replay (addressStart_checked c.entry) h.pc h.ready.main h.ready.exec
      (by exact ⟨rfl,rfl,rfl,trivial⟩))
  have mem : view (execute addresses s) = view s := by rw [eff];rfl
  refine ⟨⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩,⟨?_,?_⟩⟩
  · rw [eff]
    have sp := h.stack
    have out := h.dest
    have inp := h.source
    have cnt := h.count
    have idx := h.index
    constructor <;> simp (config := {decide := true}) [located,CPU.reg,CPU.put,CPU.advance,BitVec.ofNat_add]
      at sp out inp cnt idx ⊢ <;> simp_all only [sp,out,inp,cnt,idx,BitVec.add_sub_cancel]
  · rw [eff];change s.pc + 10#64 = _;rw [h.pc,BitVec.add_assoc];rfl
  · rw [eff]
    have p := h.source
    have idx := h.index
    simp (config := {decide := true}) [located,CPU.advance,CPU.reg,CPU.put] at p idx ⊢
    rw [idx,p,scaled,BitVec.add_comm];rfl
  · rw [eff]
    have p := h.dest
    have idx := h.index
    simp (config := {decide := true}) [located,CPU.advance,CPU.reg,CPU.put] at p idx ⊢
    rw [idx,p,scaled];rfl

theorem Cursor.decrease_public (h : Cursor c (i+1) 186 s) (g : Cursor d (i+1) 186 t) (same : Public c d) :
    observations retreat s = observations retreat t ∧ (observations retreat s).length ≤ 4 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  simp (config := {decide := true}) [retreat,observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]


theorem Cursor.decrease (h : Cursor c (i+1) 186 s) :
    Passed c i 188 s (execute retreat s) (observations retreat s) := by
  have eff := retreat_effect s
  have path : c.Path s (observations retreat s) (execute retreat s) :=
    embed_main (fragment_replay (retreat_checked c.entry) h.pc h.ready.main h.ready.exec
      (by exact ⟨rfl,trivial⟩))
  have mem : view (execute retreat s) = view s := by rw [eff];rfl
  refine ⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩
  · rw [eff]
    have sp := h.stack
    have out := h.dest
    have inp := h.source
    have cnt := h.count
    have idx := h.index
    constructor <;> simp (config := {decide := true}) [located,CPU.reg,CPU.put,CPU.advance,BitVec.ofNat_add]
      at sp out inp cnt idx ⊢ <;> simp_all only [sp,out,inp,cnt,idx,BitVec.add_sub_cancel]
  · rw [eff];change s.pc + 2#64 = _;rw [h.pc,BitVec.add_assoc];rfl

theorem Cursor.findBack_public (h : Cursor c i 188 s) (g : Cursor d i 188 t) (same : Public c d) :
    observations addresses s = observations addresses t ∧ (observations addresses s).length ≤ 4 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  simp (config := {decide := true}) [addresses,observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]


theorem Cursor.findBack (h : Cursor c i 188 s) :
    Passed c i 198 s (execute addresses s) (observations addresses s) ∧
    Addressed c i (execute addresses s) := by
  have eff := address_effect s
  have path : c.Path s (observations addresses s) (execute addresses s) :=
    embed_main (fragment_replay (addressEnd_checked c.entry) h.pc h.ready.main h.ready.exec
      (by exact ⟨rfl,rfl,rfl,trivial⟩))
  have mem : view (execute addresses s) = view s := by rw [eff];rfl
  refine ⟨⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩,⟨?_,?_⟩⟩
  · rw [eff]
    have sp := h.stack
    have out := h.dest
    have inp := h.source
    have cnt := h.count
    have idx := h.index
    constructor <;> simp (config := {decide := true}) [located,CPU.reg,CPU.put,CPU.advance,BitVec.ofNat_add]
      at sp out inp cnt idx ⊢ <;> simp_all only [sp,out,inp,cnt,idx,BitVec.add_sub_cancel]
  · rw [eff];change s.pc + 10#64 = _;rw [h.pc,BitVec.add_assoc];rfl
  · rw [eff]
    have p := h.source
    have idx := h.index
    simp (config := {decide := true}) [located,CPU.advance,CPU.reg,CPU.put] at p idx ⊢
    rw [idx,p,scaled,BitVec.add_comm];rfl
  · rw [eff]
    have p := h.dest
    have idx := h.index
    simp (config := {decide := true}) [located,CPU.advance,CPU.reg,CPU.put] at p idx ⊢
    rw [idx,p,scaled];rfl

end Crypto.Kzg.BatchInverse.RISCV64
