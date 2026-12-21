import Proofs.KzgVerifyCellKzgProofBatch.DomainResult
import Proofs.KzgVerifyCellKzgProofBatch.X86ExpansionPass

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Expansion
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

open RootsOfUnity (outputRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.KzgBitReversal.X86_64 (stackRegion link_address)

variable {c : Context} {s t u : Cpu} {xs log ys events : Log}
  {j : First c s} {k : Second c t}

attribute [local irreducible] args launch

theorem Second.dest (a : Second c t) : a.call.cpu.regs.get .rdi = t.regs.get .r15 := by
  rw [a.machine]
  exact a.ready.fields.2.1

theorem Second.extent (a : Second c t) :
    (outputRegion (t.regs.get .r15) 8192).Valid := by
  have valid := a.call.arrayExtent
  rw [a.bits,a.stride] at valid
  rw [← a.dest]
  exact valid

theorem Second.keep (a : Second c t) (p : Address)
    (inside : (outputRegion (t.regs.get .r15) 8192).Contains p) :
    (byteView a.call.cpu.mem).cells p = (byteView t.mem).cells p := by
  have sep := a.call.arrayStack
  rw [a.bits,a.stride,a.dest] at sep
  have away : ¬(stackRegion a.call.cpu).Contains p := fun bad => sep p ⟨inside,bad⟩
  have h : a.call.cpu.mem = t.mem.writeSize .q (a.call.cpu.regs.get .rsp) (resume c .reverse) := by
    rw [a.machine,a.ready.pushed,a.ready.fields.1]
  have fit : 56 + 8 ≤ (stackRegion a.call.cpu).bytes := by change 56 + 8 ≤ 64; decide
  have slot : regionSlice (stackRegion a.call.cpu) 56 8 =
      (⟨a.call.cpu.regs.get .rsp,8⟩ : Crypto.Baseline.Region) := by
    exact congrArg (fun q => Crypto.Baseline.Region.mk q 8) (link_address a.call.cpu).symm
  have valid := regionSlice_valid _ _ _ a.call.stackExtent fit
  have sub := regionSlice_inside _ _ _ a.call.stackExtent fit
  rw [slot] at valid sub
  rw [h,Crypto.X86_64.byteView_write64]
  exact Crypto.BlsPairingCheck.outside_store _ _ valid _ (fun hit => away (sub p hit))

theorem Reversal.domain (h : Natural j xs log t) (r : Reversal k ys events u) :
    Shifts.TableReady (s.regs.get .r15) (byteView u.mem) := by
  have work : t.regs.get .r15 = s.regs.get .r15 := h.back.2.2.2.2.2.2.2.1
  have eq := r.body.entries
  rw [k.dest] at eq
  have natural := h.prefix
  rw [← work] at natural ⊢
  exact Shifts.prepare k.extent natural k.keep eq

#print axioms Second.dest
#print axioms Second.extent
#print axioms Second.keep
#print axioms Reversal.domain
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Expansion
