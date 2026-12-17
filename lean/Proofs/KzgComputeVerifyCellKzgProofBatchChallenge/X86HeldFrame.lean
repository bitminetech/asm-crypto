import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ItemSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Transfer
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

structure HeldFrame (s : Cpu) (b : Buffers) (u v : Cpu) : Prop where
  spills : Same (byteView u.mem) (byteView v.mem) (spill s)
  output : Same (byteView u.mem) (byteView v.mem) b.output
  platform : platformState v = platformState u

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}

theorem HeldFrame.trans (a : HeldFrame s b u v) (d : HeldFrame s b v w) :
    HeldFrame s b u w :=
  ⟨a.spills.trans d.spills,a.output.trans d.output,
    d.platform.trans a.platform⟩

theorem Coupled.held (same : Coupled (ownership b (Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.stack s) fixed) u v)
    (a : EntryData s b q fixed) : HeldFrame s b u v :=
  ⟨fun p hit => same.cell p (.inr (.inl (a.spill_inside p hit))),
    fun p hit => same.cell p (.inr (.inr (.inr hit))),
    same.platform⟩

theorem Launch.held {c : CallSite} (l : Launch s u v c base)
    (a : EntryData s b q fixed) (platform : platformState v = platformState u) : HeldFrame s b u v := by
  refine ⟨l.away l.frame.spillLink,l.away ?_,?_⟩
  · exact fun p h => a.regions.stackOutput p ⟨l.frame.held p h.1,h.2⟩
  · exact platform

theorem HeldFrame.store (a : EntryData s b q fixed) (ready : b.Ready q) (i : Fin q.m)
    (effect : (byteView v.mem) = b.insert q.m i.val (byteView u.mem))
    (fixedCPU : platformState v = platformState u) : HeldFrame s b u v := by
  refine ⟨?_,?_,fixedCPU⟩
  · rw [effect]
    exact write_away _ _ _ (ready.slot i).1 fun p hit =>
      a.regions.stackStorage p ⟨a.spill_inside p hit.2,Iteration.inside_slot ready i p hit.1⟩
  · rw [effect]
    exact write_away _ _ _ (ready.slot i).1 fun p hit =>
      ready.separate p ⟨Iteration.inside_slot ready i p hit.1,hit.2⟩

theorem HeldFrame.same (b : Buffers) (s : Cpu) (mem : v.mem = u.mem)
    (platform : platformState v = platformState u) : HeldFrame s b u v := by
  refine ⟨?_,?_,platform⟩ <;> rw [mem] <;> exact fun _ _ => rfl

theorem HeldFrame.localWrite (a : EntryData s b q fixed) (value : Val)
    (level : u.regs.get .rsp = s.regs.get .rsp - 72#64)
    (write : v.mem = u.mem.writeSize .q (counter u) value)
    (platform : platformState v = platformState u) : HeldFrame s b u v := by
  have localsEq : locals u = locals (saved s) := by rw [locals,locals,saved,framed_stack,level]
  have valid : (locals u).Valid := by rw [localsEq];exact a.local_frame.valid
  have keep (r : Region) (apart : (locals (saved s)).Disjoint r) :
      Same (byteView u.mem) (byteView v.mem) r := by
    rw [write,byteView_write64]
    exact store_local _ _ valid 16 (by decide) _ (by rw [localsEq];exact apart)
  exact ⟨keep _ a.local_spill,keep _ (fun p hit =>
    a.regions.stackOutput p ⟨a.local_inside p hit.1,hit.2⟩),platform⟩



#print axioms HeldFrame.store
#print axioms Coupled.held
#print axioms Launch.held
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
