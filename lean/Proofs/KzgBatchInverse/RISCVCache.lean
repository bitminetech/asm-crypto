import Proofs.KzgBatchInverse.RISCVPosition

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




structure Cached (c : Context) (i : Nat) (s t : CPU) : Prop where
  cursor : Cursor c i 112 t
  input : t.reg 21#5 = (slot c.req.source i).base
  stored : Stored (slot c.req.dest i) (view s) (view t) (residue (view s) c.frame.product.base)

variable {c d : Context} {s t u v : CPU} {i : Nat}

theorem Cursor.cache (h : Cursor c i 88 s) (hi : i < c.req.count)
    (source : s.reg 21#5 = (slot c.req.source i).base)
    (dst : s.reg 22#5 = (slot c.req.dest i).base) :
    c.Path s (observations (copyBlock .output) s) (execute (copyBlock .output) s) ∧ Cached c i s (execute (copyBlock .output) s) := by
  have p := h.save (k := .output) hi (fun _ => dst) (cache_checked c.entry)
  exact ⟨p.path,p.cursor,p.input.trans source,p.store⟩

theorem Cursor.cache_public (h : Cursor c i 88 s) (g : Cursor d i 88 t)
    (same : Public c d) (hi : i < c.req.count)
    (dst : s.reg 22#5 = (slot c.req.dest i).base)
    (other : t.reg 22#5 = (slot d.req.dest i).base) :
    observations (copyBlock .output) s = observations (copyBlock .output) t ∧ (observations (copyBlock .output) s).length ≤ 8 := by
  exact h.save_public g same hi (fun _ => dst) (fun _ => other)

theorem cache_pair (same : Public c d) (hi : i < c.req.count)
    (h : Cursor c i 78 s) (g : Cursor d i 78 t) :
    ∃ u v, ∃ es : List (List Access), c.Path s es u ∧ d.Path t es v ∧ es.length ≤ 12 ∧
      Cached c i s u ∧ Cached d i t v := by
  have ⟨p,loc⟩ := h.findFront
  have ⟨q,loc2⟩ := g.findFront
  have ⟨sp,lp⟩ := h.findFront_public g same
  have ⟨sc,lc⟩ := p.regs.cache_public q.regs same hi loc.output loc2.output
  have ⟨l,a⟩ := p.regs.cache hi loc.input loc.output
  have ⟨r,b⟩ := q.regs.cache (by rw [← same.req];exact hi) loc2.input loc2.output
  have right := q.path.append r
  rw [← sp,← sc] at right
  refine ⟨_,_,_,p.path.append l,right,?_,⟨a.cursor,a.input,?_⟩,⟨b.cursor,b.input,?_⟩⟩
  · rw [List.length_append];exact Nat.add_le_add lp lc
  · rw [← p.mem];exact a.stored
  · rw [← q.mem];exact b.stored

end Crypto.Kzg.BatchInverse.RISCV64
