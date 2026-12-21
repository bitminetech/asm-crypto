import Proofs.KzgRecoverCellsAndKzgProofs.X86SpectralPlain

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Transforms (Step Matches input output)
open Arena (VectorAt)
open Duplicate (Core)
open Crypto.Kzg.Fft (Request)
open Crypto.Kzg.Fft.X86_64 (layoutAt request SameCaller instructionBound Caller)
variable {b : Step}

attribute [local irreducible] args launch

open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.BatchInverse (words)

theorem Ready.link {b : Step} (r : Ready c b s) (bank : Core l v u ys s)
    (q : Address) (away : ¬(stack u).returnSlot.Contains q) :
    (byteView (launch c b s).mem).cells q = (byteView s.mem).cells q := by
  have valid : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid bank.data.table.room.space.room)
      (by change 2352 + 8 ≤ 2448; decide)
  rw [r.pushed,Crypto.X86_64.byteView_write64,bank.sp]
  exact Crypto.BlsPairingCheck.outside_store _ _ valid q away

variable {a : Plain b c s}

theorem Pass.back (h : Pass a xs log t) :
    t.rip = resume c b ∧ Keep b s t := by
  have back := h.execution.back
  rw [a.machine] at back
  exact a.ready.returned back

theorem Pass.frame (h : Pass a xs log t) (d : Data b l v u ys s) :
    Impact l v (stack u) b.buffer (byteView s.mem) (byteView t.mem) := by
  have frame : (layoutAt a.callee.ctx.entry).area = stackRegion (stack u).child 208 := by
    rw [a.machine]
    change stackRegion ((launch c b s).regs.get .rsp) 208 = _
    rw [a.ready.fields.1,d.sp]
    rfl
  have result := h.execution.frame
  have ptr := (a.request_eq d)
  unfold Crypto.Kzg.Fft.X86_64.Context.req at result
  rw [ptr,(matches_spec c l v b).values,frame,a.machine] at result
  constructor
  intro q free link miss
  exact (result q (free 208 (by change _ ≤ 2352; decide)) miss).trans (a.ready.link d.toCore q link)

theorem Ready.before (r : Ready c b s) (d : Data b l v u ys s) :
    VectorAt l v b.buffer (byteView (launch c b s).mem) (input v ys.toArray b) ∧
    Arena.Roots l v (byteView (launch c b s).mem) := by
  have f : Impact l v (stack u) .temporary (byteView s.mem) (byteView (launch c b s).mem) :=
    ⟨fun q _ link _ => r.link d.toCore q link⟩
  have room := d.data.table.room
  exact ⟨f.vector room (by cases b <;> intro h <;> cases h) (by cases b <;> rfl) d.dataIn,
    f.roots room (by intro h; cases h) d.data.roots⟩

theorem Pass.values (h : Pass a xs log t) (d : Data b l v u ys s) :
    VectorAt l v b.buffer (byteView t.mem) (Transforms.output v ys.toArray b) := by
  obtain ⟨val,roots⟩ := a.ready.before d
  apply (matches_spec c l v b).transform val roots
  have out := h.execution.output
  unfold Crypto.Kzg.Fft.X86_64.Context.req at out
  rw [a.request_eq d,a.machine] at out
  simp only [Transforms.answer,a.plain,Bool.false_eq_true,if_false]
  exact out

theorem Pass.core (h : Pass a xs log t) (d : Data b l v u ys s) : Core l v u ys t := by
  obtain ⟨eq,live⟩ := h.back.2.main d.toCore
  exact d.toCore.update eq live (h.frame d) (by cases b <;> intro p <;> cases p)

#print axioms Ready.link
#print axioms Pass.back
#print axioms Pass.frame
#print axioms Ready.before
#print axioms Pass.values
#print axioms Pass.core
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
