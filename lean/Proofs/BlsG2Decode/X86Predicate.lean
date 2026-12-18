import Proofs.BlsG2Decode.X86Admission
import Proofs.BlsG2InSubgroup.X86Complete

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG2InSubgroup.X86_64 (Included)
open Crypto.BlsG2Uncompress.X86_64 (callerInput callerLink linkedCode linkedLiteral callerScope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG2Double (readPoint decode)
open Crypto.BlsG2InSubgroup (bit test)
open Crypto.BlsG2InSubgroup.X86_64 (Complete native_pair stepsBound Same)
open Crypto.X86_64 (byteView_read64)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

structure PredicateDone (adx : Bool) (base : Val) (rights : Authority) (s t : Cpu)
    (point : BlsG2Neg.Point) (events : List Event) : Prop where
  run : Walk adx base rights (scope adx base s) s events t
  shared : ∀ p, (scope adx base s).shared p → t.mem.read p = s.mem.read p
  pc : t.rip = base + (if test (decode point) then 73#64 else 608#64)
  stack : t.regs.get .rsp = s.regs.get .rsp - 360#64
  dst : t.regs.get .rbp = s.regs.get .rsi
  live : t.ms = none
  slots : KeptSlots s t
  output : ∀ p, (callerOutput s).Contains p → t.mem.read p = s.mem.read p
  point : readPoint (byteView t.mem) (pointSlot s).base = point

private theorem finish_predicate {adx base rights s prior child w priorEvents enterEvents subEs point}
    (res : ResourcesAt adx base rights s) (parsed : Parsed adx base rights s prior priorEvents)
    (entry : SubgroupEntered base s prior child)
    (call : LinkedReplay (wrapperFamily adx base) rights prior enterEvents child)
    (spec : BlsG2Uncompress.reference (callerEncoded s) = some point)
    (ret : @Complete ⟨adx⟩ (subgroupBase base) (subgroup_invocation res parsed call entry spec) w subEs) :
    PredicateDone adx base rights s (execute [predicateTest,predicateBranch] w) point
      (((priorEvents ++ enterEvents) ++ subEs) ++ predicateEvents (base + 58#64) (s.regs.get .rsp - 360#64)) := by
  letI : FeatureProfile := ⟨adx⟩
  have b := res.boundary
  have valid := writable_valid b.wrapper.extent
  have stored := point_after_subgroup_entry b.wrapper entry (parsed.point _ spec)
  have pc : w.rip = base + 58#64 := ret.pc.trans (subgroup_link entry)
  have stack : w.regs.get .rsp = s.regs.get .rsp - 360#64 := by
    rw [show w.regs.get .rsp = child.regs.get .rsp + 8#64 from ret.stack, entry.stack]
    bv_omega
  have dst : w.regs.get .rbp = prior.regs.get .rbp := (ret.saved (1 : Fin 6)).trans entry.savedOutput
  have word : flag w = bit (test (decode point)) := by
    have val : (byteView w.mem).read64 (child.regs.get .rsi) =
        bit (test (decode (readPoint (byteView child.mem) (child.regs.get .rdi)))) := ret.value
    rw [stored, ← byteView_read64, entry.flag] at val
    rw [flag, stack]; exact val
  have frame (p : Val) (away : ¬(ownedStack child).Contains p) (out : ¬(outputRegion child).Contains p) :
      w.mem.read p = child.mem.read p := ret.frame p (fun x => x.elim away out)
  have same (p : Val) (h : (scope adx base s).shared p) : w.mem.read p = s.mem.read p := by
    refine (ret.frame p ?_).trans ((call.keeps_unwritable p (b.readonly p h)).trans (parsed.shared p h))
    exact fun a => b.separate _ (.inl (predicate_exclusive (adx := adx) entry valid p a)) h
  have observed : readPoint (byteView w.mem) (pointSlot s).base = point := by
    rw [← entry.point, ← stored]
    have addr : (BlsG2Double.pointRegion (child.regs.get .rdi)).Valid := by
      rw [entry.point]
      change (pointSlot s).Valid
      rw [point_slice]
      exact Core.x86.slot_valid _ valid .point
    apply point_frame addr
    intro p hit
    have split := subgroup_disjoint entry valid
    have kept := frame p (fun a => split.2.1 p ⟨a, hit⟩) (fun a => split.2.2 p ⟨hit, a⟩)
    simp only [byteView, Arm64.Memory.ofFn, kept]
  have walked : Walk adx base rights (scope adx base s) child subEs w :=
    Walk.subgroup (predicate_included entry valid) ret.path
  have trace := (parsed.run.append (b.walk call)).append walked
  obtain ⟨routing, effect⟩ := predicate_path pc (b.loaded same)
    b.wrapper.code ret.live b.wrapper.reject (read_flag_grant b.wrapper stack)
  rw [pc, stack] at routing
  have slots := subgroup_leave_saved b.wrapper entry parsed.slots frame
  refine ⟨trace.append (b.walk routing), (fun p h => by rw [effect.memory]; exact same p h),
    ?_, ?_, ?_, effect.live, slots.relay ?_, ?_, ?_⟩
  · rw [effect.pc, pc, word]
    cases test (decode point) <;> simp [bit, BitVec.add_assoc]
  · rw [effect.registers]; exact stack
  · rw [effect.registers, dst]; exact parsed.dst
  · intro p _
    rw [effect.memory]
  · intro p hit
    rw [effect.memory]
    exact (subgroup_leave_output b.wrapper b.output entry frame p hit).trans (parsed.output p hit)
  · rw [effect.memory]
    exact observed

def predicateBound (adx : Bool) : Nat := @stepsBound ⟨adx⟩

theorem pair_predicate {adx base ra rb a b es x y point}
    (left : ResourcesAt adx base ra a) (right : ResourcesAt adx base rb b) (same : SamePublic a b)
    (pa : Parsed adx base ra a x es) (pb : Parsed adx base rb b y es)
    (refA : BlsG2Uncompress.reference (callerEncoded a) = some point) :
    ∃ more u v, PredicateDone adx base ra a u point more ∧ PredicateDone adx base rb b v point more ∧
      more.length ≤ es.length + predicateBound adx + 5 := by
  letI : FeatureProfile := ⟨adx⟩
  have refB : BlsG2Uncompress.reference (callerEncoded b) = some point := same.bytes ▸ refA
  have pcA := pa.pc
  have pcB := pb.pc
  simp [refA] at pcA
  simp [refB] at pcB
  obtain ⟨u, callA, ua⟩ := launch_subgroup left.boundary.wrapper (left.boundary.loaded pa.shared) pcA pa.live pa.stack
  obtain ⟨v, callB, vb⟩ := launch_subgroup right.boundary.wrapper (right.boundary.loaded pb.shared) pcB pb.live pb.stack
  have shared : Same u v := by
    refine ⟨by rw [ua.stack, vb.stack, same.stack], ?_, ?_, (subgroup_link ua).trans (subgroup_link vb).symm⟩
    · rw [ua.point, vb.point]; simp only [pointSlot, same.stack]
    · rw [ua.flag, vb.flag]; simp only [flagSlot, same.stack]
  obtain ⟨outA, outB, subEs, len, ra', rb'⟩ := native_pair
    (c := subgroup_invocation left pa callA ua refA) (d := subgroup_invocation right pb callB vb refB) shared
  have doneA := finish_predicate left pa ua callA refA ra'
  have doneB := finish_predicate right pb vb callB refB rb'
  rw [← same.stack] at doneB
  refine ⟨_, _, _, doneA, doneB, ?_⟩
  simp only [List.length_append]
  change es.length + 3 + subEs.length + 2 ≤ _
  change subEs.length ≤ predicateBound adx at len
  omega

#print axioms pair_predicate

end Crypto.BlsG2Decode.X86_64
