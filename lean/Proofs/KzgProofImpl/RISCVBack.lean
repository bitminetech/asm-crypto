import Proofs.KzgProofImpl.RISCVResume
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

variable {es fs : List (List Access)}

structure Evaluated (c : Context) (s t : CPU) : Prop where
  running : Running c t
  pc : t.pc = c.base + 64#64
  fixed : Crypto.Kzg.ProofImpl.Fixed c.req (view s) (view t)
  result : residue (view t) c.req.y = FrInverse.encodeValue (c.req.eval.answer (view s))

theorem Transit.eval_frame (a : Transit c .evaluate s u es)
    (stable : ∀ p, ¬(Evaluate.RISCV64.layoutAt u).area.Contains p →
      ¬(Evaluate.RISCV64.request u).writable p → (view t).cells p = (view u).cells p) :
    ReturnFrame c.req c.frame (view u) (view t) c.req.eval.writable := by
  rw [a.evaluate_request] at stable
  exact ⟨fun p hp => stable p (mt (a.eval_child.area.inside p) hp)⟩

theorem Transit.evaluated (a : Transit c .evaluate s u es)
    (stable : ReturnFrame c.req c.frame (view u) (view t) c.req.eval.writable)
    (res : Evaluate.RISCV64.Result u t) (active : Active c t) : Evaluated c s t := by
  have l := a.start.active.ready.layout
  have before := reserved l a.memory
  have out := res.output
  rw [a.evaluate_request] at out
  obtain ⟨h,p⟩ := a.push.resume (eval_returns res) active
  have eq := (before.space l).shared.eval l.valid
  refine ⟨h,p,(before.chain stable (fun _ x => .inl x)).shared l (fun _ x => l.eval_writable x),?_⟩
  rw [Evaluate.Request.answer,eq.1,eq.2] at out
  exact out

theorem Transit.hit_frame (a : Transit c .hit s u es)
    (i₀ : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) (hi : i < 4096)
    (stable : ∀ p, ¬(QuotientInDomain.RISCV64.layoutAt u).area.Contains p →
      ¬(QuotientInDomain.RISCV64.request u).writable p → (view t).cells p = (view u).cells p) :
    ReturnFrame c.req c.frame (view u) (view t) (c.req.hit i).writable := by
  rw [a.hit_request i₀ off] at stable
  exact ⟨fun p hp => stable p (mt (a.hit_child.area.inside p) hp)⟩

theorem Transit.wrote_hit (a : Transit c .hit s u es)
    (i₀ : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) (hi : i < 4096)
    (valid : (c.req.hit i).Canonical (view s)) (answer : (c.req.hit i).answer (view s) = FrInverse.encodeValue x)
    (stable : ReturnFrame c.req c.frame (view u) (view t) (c.req.hit i).writable)
    (res : QuotientInDomain.RISCV64.Result u t) (active : Active c t) :
    AfterHit c t i ∧ Store c.req (slot c.req.quotient i) (view s) (view t) x := by
  have l := a.start.active.ready.layout
  have before := reserved l a.memory
  have both := before.chain stable (fun _ x => .inl x)
  have out := res.output
  rw [a.hit_request i₀ off,(before.args l hi valid).2,answer] at out
  exact ⟨a.after_hit hi i₀ (hit_returns res) active both,both.hit l out⟩


end Crypto.Kzg.ProofImpl.RISCV64
