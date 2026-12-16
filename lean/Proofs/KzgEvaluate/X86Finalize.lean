import Proofs.KzgEvaluate.X86LiteralPath
import Proofs.KzgEvaluate.Finalize
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

variable {es fs gs hs js : List (Event)} {m n p q o : Cpu}

structure Powered (c : Context) (s t : Cpu) (es : List (Event)) : Prop where
  path : c.Path s es t
  effect : FieldCall c.frame (temp c.frame) (view s) (view t) (Fr.powNat c.point 4096)
  after : TailBefore c t .minus

theorem Computed.input (h : Computed c s t es) (a : LoadedLiteral c t m false fs) :
    PowerInput c.req c.frame (view m) c.point :=
  PowerInput.start a.running.active.ready.layout h.point a.result

theorem Computed.minus (h : Computed c s t es) (a : LoadedLiteral c t m false fs) (b : Powered c m n gs) :
    Evaluate.Inputs c.req c.frame 0 .minus (view n) (Fr.powNat c.point 4096) Fr.one :=
  minus_inputs a.running.active.ready.layout h.roots a.result b.effect

theorem Computed.factor (h : Computed c s t es) (a : LoadedLiteral c t m false fs) (b : Powered c m n gs)
    (sub : TailStep c n p .minus (Fr.powNat c.point 4096) Fr.one hs) :
    Evaluate.Inputs c.req c.frame 0 .factor (view p) c.weighted (Fr.powNat c.point 4096 - Fr.one) :=
  factor_inputs a.running.active.ready.layout h.result a.result b.effect sub.effect

abbrev Context.product (c : Context) := c.weighted * (Fr.powNat c.point 4096 - Fr.one)

theorem resolve (h : Exhausted c s)
    (w : TailStep c p q .finish c.product (Fr.ofNat 4096).inverse js) : Resolved c q := by
  refine ⟨⟨w.running,w.pc⟩,?_⟩
  rw [Request.answer_miss h.miss]
  exact w.effect.result

def finalCost := (7 + fieldCost .minus) + (7 + fieldCost .factor) + 7 + (7 + fieldCost .finish)

theorem final_ops (h : Exhausted c s) (g : Exhausted d t) (same : Public c d)
    (a : Computed c s u es) (b : Computed d t v es)
    (j : LoadedLiteral c u m false fs) (k : LoadedLiteral d v n false fs)
    (l : Powered c m p gs) (r : Powered d n q gs) :
    ∃ x y z, c.Path p z x ∧ d.Path q z y ∧ Resolved c x ∧ Resolved d y ∧ z.length ≤ finalCost := by
  obtain ⟨_,_,e₁,u₁,v₁,n₁⟩ := tail_pair l.after r.after same (.inl rfl) (a.minus j l) (b.minus k r)
  obtain ⟨_,_,e₂,u₂,v₂,n₂⟩ := tail_pair (op := .factor) (u₁.next rfl) (v₁.next rfl) same
    (.inr (.inl rfl)) (a.factor j l u₁) (b.factor k r v₁)
  obtain ⟨_,_,e₃,u₃,v₃,n₃⟩ := literal_pair u₂.running v₂.running same true u₂.pc v₂.pc
  obtain ⟨x,y,e₄,u₄,v₄,n₄⟩ := tail_pair (op := .finish) ⟨u₃.running,u₃.pc⟩ ⟨v₃.running,v₃.pc⟩ same
    (.inr (.inr rfl)) (finish_inputs u₂.running.active.ready.layout u₂.effect u₃.result)
    (finish_inputs v₂.running.active.ready.layout v₂.effect v₃.result)
  refine ⟨x,y,_,((u₁.path.append u₂.path).append u₃.path).append u₄.path,
    ((v₁.path.append v₂.path).append v₃.path).append v₄.path,resolve h u₄,resolve g v₄,?_⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add n₁ n₂) n₃) n₄

#print axioms final_ops
end Crypto.Kzg.Evaluate.X86_64
