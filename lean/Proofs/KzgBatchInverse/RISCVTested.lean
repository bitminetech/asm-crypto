import Proofs.KzgBatchInverse.RISCVScan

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




variable {c d : Context} {s t : CPU} {i : Nat} {value : Nat}

theorem Cursor.branchFront_public (h : Cursor c i 112 s) (g : Cursor d i 112 t)
    (same : Public c d) (hi : i < c.req.count)
    (ptr : s.reg 21#5 = (slot c.req.source i).base)
    (ptr' : t.reg 21#5 = (slot d.req.source i).base)
    (left : residue (view s) (slot c.req.source i).base = value)
    (right : residue (view t) (slot d.req.source i).base = value) :
    observations testForward s = observations testForward t ∧ (observations testForward s).length ≤ 10 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have eq : s.reg 21#5 = t.reg 21#5 := by rw [ptr,ptr',same.req]
  exact frontTest_public s t pc eq

theorem Cursor.branchFront (h : Cursor c i 112 s) (hi : i < c.req.count)
    (ptr : s.reg 21#5 = (slot c.req.source i).base)

    (val : residue (view s) (slot c.req.source i).base = value) :
    Passed c i (if value = 0 then 170 else 144) s (execute testForward s) (observations testForward s) ∧
      Pointers c i .forward (execute testForward s) := by
  have acc := h.ready.readable (h.layout.source hi)
  rw [← ptr] at acc val
  have eff := (test_effect s).1
  have path : c.Path s (observations testForward s) (execute testForward s) :=
    embed_main (fragment_replay (scanStart_checked c.entry) h.pc h.ready.main h.ready.exec (frontTest_grants s acc))
  have mem : view (execute testForward s) = view s := by rw [eff];rfl
  refine ⟨⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩,?_⟩
  · rw [eff]
    have sp := h.stack
    have out := h.dest
    have inp := h.source
    have cnt := h.count
    have idx := h.index
    constructor <;> simp (config := {decide := true}) [reduced,CPU.reg,CPU.put,CPU.advance]
      at sp out inp cnt idx ⊢ <;> simp_all only [sp,out,inp,cnt,idx]
  · change residue s.mem (s.reg 21#5) = value at val
    rw [eff,val]
    split <;> simp only [reduced,CPU.put,CPU.advance,h.pc,BitVec.add_assoc] <;> rfl
  · rw [eff]
    constructor
    · simpa (config := {decide := true}) [reduced,CPU.reg,CPU.put,CPU.advance] using ptr
    · exact fun h => (h rfl).elim

theorem Cursor.branchBack_public (h : Cursor c i 198 s) (g : Cursor d i 198 t)
    (same : Public c d) (hi : i < c.req.count)
    (ptr : s.reg 21#5 = (slot c.req.source i).base)
    (ptr' : t.reg 21#5 = (slot d.req.source i).base)
    (left : residue (view s) (slot c.req.source i).base = value)
    (right : residue (view t) (slot d.req.source i).base = value) :
    observations testBack s = observations testBack t ∧ (observations testBack s).length ≤ 10 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have eq : s.reg 21#5 = t.reg 21#5 := by rw [ptr,ptr',same.req]
  exact backTest_public s t pc eq

theorem Cursor.branchBack (h : Cursor c i 198 s) (hi : i < c.req.count)
    (ptr : s.reg 21#5 = (slot c.req.source i).base)
    (dst : s.reg 22#5 = (slot c.req.dest i).base)
    (val : residue (view s) (slot c.req.source i).base = value) :
    Passed c i (if value = 0 then 230 else 248) s (execute testBack s) (observations testBack s) ∧
      Addressed c i (execute testBack s) := by
  have acc := h.ready.readable (h.layout.source hi)
  rw [← ptr] at acc val
  have eff := (test_effect s).2
  have path : c.Path s (observations testBack s) (execute testBack s) :=
    embed_main (fragment_replay (scanEnd_checked c.entry) h.pc h.ready.main h.ready.exec (backTest_grants s acc))
  have mem : view (execute testBack s) = view s := by rw [eff];rfl
  refine ⟨⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩,?_⟩
  · rw [eff]
    have sp := h.stack
    have out := h.dest
    have inp := h.source
    have cnt := h.count
    have idx := h.index
    constructor <;> simp (config := {decide := true}) [reduced,CPU.reg,CPU.put,CPU.advance]
      at sp out inp cnt idx ⊢ <;> simp_all only [sp,out,inp,cnt,idx]
  · change residue s.mem (s.reg 21#5) = value at val
    rw [eff,val]
    split <;> simp only [reduced,CPU.put,CPU.advance,h.pc,BitVec.add_assoc] <;> rfl
  · rw [eff]
    constructor
    · simpa (config := {decide := true}) [reduced,CPU.reg,CPU.put,CPU.advance] using ptr
    · simpa (config := {decide := true}) [reduced,CPU.reg,CPU.put,CPU.advance] using dst

end Crypto.Kzg.BatchInverse.RISCV64
