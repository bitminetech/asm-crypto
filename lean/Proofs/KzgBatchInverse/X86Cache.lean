import Proofs.KzgBatchInverse.X86Position

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)




structure Cached (c : Context) (i : Nat) (s t : Cpu) : Prop where
  cursor : Cursor c i 124 t
  input : t.regs.get .r14 = (slot c.req.source i).base
  stored : Stored (slot c.req.dest i) (view s) (view t) (residue (view s) c.frame.product.base)

variable {c d : Context} {s t u v : Cpu} {i : Nat}

theorem Cursor.cache (h : Cursor c i 90 s) (hi : i < c.req.count)
    (source : s.regs.get .r14 = (slot c.req.source i).base)
    (dst : s.regs.get .r15 = (slot c.req.dest i).base) :
    c.Path s (parentTrace (copyBlock .output) s) (execute (copyBlock .output) s) ∧ Cached c i s (execute (copyBlock .output) s) := by
  have p := h.save (k := .output) hi (fun _ => dst) (cache_checked c.adx)
  exact ⟨p.path,p.cursor,p.input.trans source,p.store⟩

theorem Cursor.cache_public (h : Cursor c i 90 s) (g : Cursor d i 90 t)
    (same : Public c d) (hi : i < c.req.count)
    (dst : s.regs.get .r15 = (slot c.req.dest i).base)
    (other : t.regs.get .r15 = (slot d.req.dest i).base) :
    parentTrace (copyBlock .output) s = parentTrace (copyBlock .output) t ∧ (parentTrace (copyBlock .output) s).length ≤ 8 := by
  exact h.save_public g same hi (fun _ => dst) (fun _ => other)

theorem cache_pair (same : Public c d) (hi : i < c.req.count)
    (h : Cursor c i 76 s) (g : Cursor d i 76 t) :
    ∃ u v, ∃ es : List Event, c.Path s es u ∧ d.Path t es v ∧ es.length ≤ 12 ∧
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

end Crypto.Kzg.BatchInverse.X86_64
