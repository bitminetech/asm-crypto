import Proofs.BlsPairingCheck.X86FinalBounds

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

open Crypto.BlsMillerLoop (flip)

open Crypto.BlsFinalExponentiation.X86_64 (Constant Tables text parameters)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted restriction_subset)
open Crypto.BlsFp12CyclotomicPow.X86_64 (read_restricted)

structure FinalTable (start s : X86.Cpu) (auth : Authority) (l : Layout) : Prop where
  tables : Tables s start.mem
  code : ∀ j, (text s j).Valid
  reads : ∀ p, Constant s p → CanRead auth p
  away : ∀ p, internal l (stack start).full p → ¬Constant s p ∧ ∀ j, ¬(text s j).Contains p

structure FinalData (start : X86.Cpu) (auth : Authority) (l : Layout) : Prop where
  table : ∀ s : X86.Cpu, s.rip = finalBase start.rip → FinalTable start s auth l
  wx : ∀ p, auth.executable p → ¬auth.writable p

theorem ChildEntry.final_placed (h : ChildEntry start auth l i k .final s)
    (d : FinalTable start s auth l) (wx : ∀ p, auth.executable p → ¬auth.writable p) :
    BlsFinalExponentiation.X86_64.Placed s s (restrict auth (parameters s 2888)) := by
  have pc : s.rip = finalBase start.rip := h.target
  refine ⟨fun j => ?_,fun j => ⟨?_,fun p x w => wx p x.1 w.1⟩⟩
  · rw [final_address pc]
    exact h.placed.image (.final j)
  · intro off fit
    have old := (h.placed.execute (.final j)).code off fit
    rw [← final_address pc] at old
    exact ⟨old.1,old.2,.inl (.inl ⟨j,caller_region_contains_offset _ (d.code j) off fit⟩)⟩

theorem ChildEntry.final_invocation {f : Fp12} (h : ChildEntry start auth l i k .final s)
    (data : FinalData start auth l) (v : Travel start l s)
    (input : Acc (memory s) l.work f) (header : (memory s).read64 l.queue = 2888#64) :
    ∃ c : BlsFinalExponentiation.X86_64.Invocation (finalBase start.rip), c.cpu = s ∧ c.size = 2888 ∧ Subset c.authority auth := by
  have a : FinalArgs l s := h.args
  have pc : s.rip = finalBase start.rip := h.target
  obtain ⟨b,g⟩ := h.final_bounds
  have valid := a.valid (st := stack start) h.access.frame
  rw [← a.input] at input
  rw [← a.work] at header
  have d := data.table s pc
  have agree : BlsFinalExponentiation.X86_64.Agree s s.mem start.mem := by
    intro p hit
    exact read8_of_cell p (v.kept p (fun w => (d.away p w).1 hit))
  have link := h.final_link
  change (Crypto.X86_64.byteView s.mem).read64 (s.regs.get .rsi) = _ at header
  rw [← Crypto.X86_64.byteView_read64] at header
  refine ⟨⟨s,restrict auth (parameters s 2888),2888,pc,h.live,by rw [h.stack];exact h.aligned,
    h.space le_rfl,by rw [h.link];exact h.returned,by rw [link];exact Stack.link_valid h.fits,valid,
    header,input.canonical,h.final_placed d data.wx,d.code,d.tables.keep agree,
    flip b.inputStack,flip b.outputStack,flip g.outputStack,
    (fun p hit => ⟨(d.reads p hit).1,(d.reads p hit).2,.inl (.inr (.inl hit))⟩),
    read_restricted b.readInput (fun _ hit => .inl (.inr (.inr (.inr hit)))),
    read_restricted (by rw [link];exact (h.access.stack (Stack.link_in h.fits)).1)
      (fun _ hit => .inl (.inr (.inr (.inl hit)))),
    (fun p hit => ⟨(h.final_access p hit).1.1,(h.final_access p hit).1.2,.inr hit⟩),
    (fun p hit => ⟨(h.final_access p hit).2.1,(h.final_access p hit).2.2,hit⟩),
    ?_,restricted _ _,fun p x w => data.wx p x.1 w.1⟩,rfl,rfl,restriction_subset _ _⟩
  intro p hit
  have safe := d.away p (h.final_writes p hit)
  have sep := h.final_separate p hit
  rintro (⟨j,x⟩|constant|slot|src)
  · exact safe.2 j x
  · exact safe.1 constant
  · exact sep.1 slot
  · exact sep.2 src

#print axioms ChildEntry.final_placed
#print axioms ChildEntry.final_invocation

end Crypto.BlsPairingCheck.X86_64
