import Proofs.KzgFft.X86WriteTrace

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : Cpu}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

structure InversePoint (c : Context) (s : Cpu) : Prop where
  running : Running c s
  pc : s.rip = c.base + 307#64
  depth : s.regs.get .r14 = BitVec.ofNat 64 c.req.k

theorem entering (h : At c s (.phase .mode)) (inv : c.req.inverse = true) :
    InversePoint c (Edge.inverseGuard.result s) ∧ Outside c.frame.area (view s) (view (Edge.inverseGuard.result s)) := by
  have raw := inverseGuard_effect s h.running.live (by
    rw [h.pc,BitVec.add_assoc]
    exact h.running.canonical_at 442 (by decide))
  obtain ⟨u,mem⟩ := move (e := .inverseGuard) h.running h.pc raw
  refine ⟨⟨u.running,?_,u.depth.trans h.data⟩,u.outside⟩
  rw [u.pc,h.pc,h.running.regs.flag,if_pos inv,if_neg (by decide : ¬ 1#64 = 0#64),BitVec.add_assoc]
  apply congrArg (c.base + ·)
  simp only [offset]
  decide +kernel

def fill (s : Cpu) := execute halfWrite s

theorem fill_step (start : InversePoint c s) :
    At c (fill s) (.args .double ⟨0,0,0⟩) ∧
    c.Path s (parentTrace halfWrite s) (fill s) ∧
    Outside c.frame.area (view s) (view (fill s)) ∧
    residue (view (fill s)) (temp c.frame).base = encodeValue (half c.req.k) := by
  have h := start.running
  have r := h.active.ready
  have l := r.layout
  have o := l.temporary
  have inside : ∀ p, (temp c.frame).Contains p → c.frame.area.Contains p := by
    rw [temp_eq]
    exact l.good.inside _ _ (by have := l.good.fits;unfold Stack.bytes;omega)
  have raw : Written s (fill s) c.req.k := half_effect s _ l.valid.bound start.depth h.live
  obtain ⟨live,pc,mem,sp,vals,size,roots,flag,_⟩ := raw
  have path : c.Path s (parentTrace halfWrite s) (fill s) :=
    .main (fragment_replay (fragments c.adx).halfWriteOK start.pc r.code r.rights (half_grants h) live)
  have store : Stored (temp c.frame) (view s) (view (fill s)) (halfWords c.req.k).value := by
    unfold view
    rw [mem,h.regs.stack]
    exact stored_limbs _ _ o.valid o.width _
  have keep := Preserved.stack (r := c.req) store.frame inside o.saved
  have run : Running c (fill s) := ⟨h.active.step path keep,
      ⟨sp.trans h.regs.stack,vals.trans h.regs.vals,size.trans h.regs.size,roots.trans h.regs.roots,flag.trans h.regs.flag⟩,live,h.target,h.resume⟩
  refine ⟨⟨run,?_,True.intro⟩,path,store.frame.widen inside,store.result.trans (half_encoded l.valid.positive l.valid.bound)⟩
  rw [pc,start.pc,BitVec.add_assoc]
  apply congrArg (c.base + ·)
  decide +kernel

namespace Joint
attribute [local irreducible] Edge.result fill
variable {w : Joint} {s : States}

theorem short : 100 ≤ limit :=
  ((Nat.le_add_right 100 Add.cost).trans (Nat.le_add_right _ Sub.cost)).trans (Nat.le_add_right _ Multiply.cost)

theorem write (h : w.model.holds s (.phase .mode)) (inv : w.req.inverse = true) :
    ∃ t, w.model.Step s t ∧ w.model.holds t (.args .double ⟨0,0,0⟩) ∧ w.model.Local s t ∧
      ∀ b, residue (w.model.memory t b) (temp w.frame).base = encodeValue (half w.req.k) := by
  let u := fun b => Edge.inverseGuard.result (s b)
  have a (b : Bool) := entering (atBoth h b) (by rw [w.req_eq];exact inv)
  obtain ⟨es,p,cost⟩ := matched (s := s) (w := w) .inverseGuard
    (fun b => (atBoth h b).running) (fun b => (atBoth h b).pc) (fun b => (a b).1.running)
    (by rw [(a false).1.pc,(a true).1.pc,w.agreement.base])
  have z (b : Bool) := fill_step (a b).1
  obtain ⟨eq,bound⟩ := half_trace (a false).1.running (a true).1.running
    (by rw [(a false).1.pc,(a true).1.pc,w.agreement.base])
    (by rw [(a false).1.running.regs.stack,(a true).1.running.regs.stack,w.agreement.stack])
  have q : w.model.path u (parentTrace halfWrite (u false)) (fun b => fill (u b)) := by
    intro b
    cases b
    · exact (z false).2.1
    · unfold u;rw [eq];exact (z true).2.1
  refine ⟨_,⟨_,w.model.append p q,?_⟩,fun b => (z b).1,?_,?_⟩
  · rw [List.length_append]
    exact (Nat.add_le_add cost bound).trans ((by decide : 8+10 ≤ 100).trans short)
  · intro b
    have out := (a b).2.trans (z b).2.2.1
    rw [w.stack_eq] at out
    exact out
  · intro b
    have v := (z b).2.2.2
    rw [w.stack_eq,w.req_eq] at v
    exact v

#print axioms write
end Joint
end Crypto.Kzg.Fft.X86_64
