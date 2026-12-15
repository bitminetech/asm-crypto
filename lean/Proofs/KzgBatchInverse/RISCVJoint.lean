import Proofs.KzgBatchInverse.RISCVGates
import Proofs.KzgBatchInverse.RISCVProductPair
import Proofs.KzgBatchInverse.RISCVTurn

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



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)

variable {c d : Context} {s t b v : CPU} {k : Site} {i : Nat} {x y : Fr}

theorem call_pair (h : Cursor c i (startPC k) s) (g : Cursor d i (startPC k) b) (same : Public c d) :
    ∃ t v, ∃ es : List (List Access), c.Path s es t ∧ d.Path b es v ∧ es.length ≤ 4 ∧
      Launch c k i s t ∧ Launch d k i b v := by
  obtain ⟨equal,bound⟩ := h.call_public g same
  have right := g.invoke
  rw [← equal] at right
  exact ⟨_,_,_,h.invoke,right,bound,h.launch,g.launch⟩

theorem product_pair {site : ProductSite} (same : Public c d)
    (h : Cursor c i (startPC site.site) s) (g : Cursor d i (startPC site.site) b)
    (ptr : Pointers c i site s) (ptr' : Pointers d i site b)
    (lhs : site.Inputs c.req c.frame i (view s) x y) (rhs : site.Inputs d.req d.frame i (view b) x y) :
    ∃ u w, ∃ es : List (List Access), c.Path s es u ∧ d.Path b es w ∧ es.length ≤ 4 + Multiply.cost ∧
      Multiplied c i site x y s u ∧ Multiplied d i site x y b w := by
  obtain ⟨t,v,es,p,q,len,a,z⟩ := call_pair h g same
  have left : Multiply.Factors c i site x y s t := ⟨a,ptr,lhs⟩
  have right : Multiply.Factors d i site x y b v := ⟨z,ptr',rhs⟩
  obtain ⟨u,w,fs,l,r,n,o,d'⟩ := left.paired right same
  exact ⟨u,w,_,p.append l,q.append r,by rw [List.length_append,n];exact Nat.add_le_add_right len _,o,d'⟩

theorem inverse_pair (same : Public c d)
    (a : Cursor c i 174 s) (z : Cursor d i 174 b)
    (ha : residue (view s) c.frame.product.base = encodeValue x)
    (hz : residue (view b) d.frame.product.base = encodeValue x) :
    ∃ u w, ∃ es : List (List Access), c.Path s es u ∧ d.Path b es w ∧ es.length ≤ 4 + turnBound ∧
      Inverted c i x s u ∧ Inverted d i x b w := by
  obtain ⟨t,v,es,p,q,len,h,g⟩ := call_pair (k := .invert) a z same
  obtain ⟨u,w,fs,l,r,n,o,d'⟩ := Launch.turn same h g ha hz
  exact ⟨u,w,_,p.append l,q.append r,by rw [List.length_append];exact Nat.add_le_add len n,o,d'⟩

theorem inverse_done {es : List (List Access)} (a : (engine c).Down i x [] s)
    (g : Passed c i 174 s t es) (inv : Inverted c i x t v) :
    (engine c).Finished i x [] s v := by
  have h := g.regs.layout
  refine ⟨inv.regs,Swept.base h.toSpace a.pending ?_ inv.effect.result⟩
  change Outside c.frame.area (view s) (view v)
  rw [← g.mem]
  exact inv.effect.inverse h.good

theorem invert (same : Public c d) (a : (engine c).Down i x [] s) (z : (engine d).Down i x [] b) :
    ∃ u w, ∃ es : List (List Access), c.Path s es u ∧ d.Path b es w ∧ es.length ≤ 6 + turnBound ∧
      (engine c).Finished i x [] s u ∧ (engine d).Finished i x [] b w := by
  have h : Cursor c i 74 s := a.regs
  have g : Cursor d i 74 b := z.regs
  have first := h.front_end (by simpa only [List.length_nil,Nat.add_zero] using a.pending.extent)
  have other := g.front_end (by simpa only [List.length_nil,Nat.add_zero] using z.pending.extent)
  obtain ⟨eq,len⟩ := h.front_public g same
  obtain ⟨u,w,es,p,q,bound,e,f⟩ := inverse_pair (x := x) same first.regs other.regs
    (by rw [first.mem];exact a.product) (by rw [other.mem];exact z.product)
  have right := other.path
  rw [← eq] at right
  refine ⟨u,w,_,first.path.append p,right.append q,?_,inverse_done a first e,inverse_done z other f⟩
  rw [List.length_append]
  omega

end Crypto.Kzg.BatchInverse.RISCV64
