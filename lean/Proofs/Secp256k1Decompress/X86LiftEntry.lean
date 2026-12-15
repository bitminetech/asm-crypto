import Proofs.Secp256k1Decompress.X86Resources
import Proofs.Secp256k1LiftX.X86Native

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)

def savedIntact (s u : Cpu) : Prop :=
  ∀ p, (savedArea s).Contains p → (byteView u.mem).cells p = (byteView (opened s).mem).cells p

def inputBytes (s : Cpu) := LiftX.bytesAt (byteView s.mem) (inputBuffer s).base

def liftedEntry (s : Cpu) := Child.lift.entered (dispatch s)

def liftEvents (s : Cpu) := startTrace s ++ Child.lift.events (dispatch s)

open Crypto.X86_64 (DataByte byteView_write64)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

theorem Invocation.slot_access {base : Val} {a : Authority} {s u : Cpu} (c : Invocation base a s)
    (sp : u.regs.get .rsp = (localsArea s).base) :
    ∀ p, DataByte ⟨true,u.regs.get .rsp - 8#64,8⟩ p → canonical p = true ∧ a.writable p := by
  have addr : u.regs.get .rsp - 8#64 = (stackBuffer s).base + 464#64 := by
    rw [sp,local_base]
    change s.regs.get .rsp - 216#64 - 8#64 = s.regs.get .rsp - 688#64 + 464#64
    bv_omega
  rw [addr]
  exact Crypto.Secp256k1.ModPow.X86_64.checked_access (a := a) true c.stackWrite.extent c.stackWrite.write
    464 8 (by change 472 ≤ 688; decide)

theorem Invocation.push_outside {base : Val} {a : Authority} {s u : Cpu} (c : Invocation base a s)
    (k : Child) (e : ChildEntered k base u (k.entered u))
    (sp : u.regs.get .rsp = (localsArea s).base) (p : Val)
    (away : ¬(returnSlot s).Contains p) :
    (byteView (k.entered u).mem).cells p = (byteView u.mem).cells p := by
  have valid : (returnSlot s).Valid :=
    regionSlice_valid _ _ _ c.stackRead.extent (by change 464 + 8 ≤ 688; decide)
  have delta := caller_outside_delta _ valid p away
  have addr : u.regs.get .rsp - 8#64 = (returnSlot s).base := by
    rw [sp,local_base]
    change s.regs.get .rsp - 216#64 - 8#64 = s.regs.get .rsp - 688#64 + 464#64
    bv_omega
  rw [e.memory, addr, byteView_write64]
  exact write64_cells_outside _ _ _ _ delta

theorem Invocation.slot_inside {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    ∀ p, (returnSlot s).Contains p → (stackBuffer s).Contains p :=
  regionSlice_inside _ _ _ c.stackRead.extent (by change 464 + 8 ≤ 688; decide)

theorem Invocation.slot_saved {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    (returnSlot s).Disjoint (savedArea s) :=
  regionSlices_disjoint _ _ _ _ _ c.stackRead.extent (by decide) (by change 640 + 48 ≤ 688; decide)

theorem Invocation.lift_position {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    (dispatch s).rip = base + 29#64 := by
  rw [c.dispatched.pc,c.saved.pc,c.pc,BitVec.add_assoc]
  rfl

theorem Invocation.lift_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    LinkedReplay (family base) a s (liftEvents s) (liftedEntry s) := by
  have access := c.access .main
  exact c.start_path.append (Child.lift.replay c.lift_position c.dispatched.live
    (c.start_path.keeps_code access (c.code .main)) ⟨access.code,access.separate⟩
    (c.slot_access (c.dispatched.stack.trans c.saved.stack)))

theorem Invocation.lift_ready {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    Ready false base s (liftedEntry s) ∧ savedIntact s (liftedEntry s) := by
  have d := c.dispatched
  have v := c.saved
  have sp := d.stack.trans v.stack
  have e := Child.lift.entry (base := base) (s := dispatch s) c.lift_position d.live c.liftCanonical
  have same (p : BitVec 64) (away : ¬(returnSlot s).Contains p) :
      (byteView (liftedEntry s).mem).cells p = (byteView (opened s).mem).cells p := by
    unfold liftedEntry
    rw [c.push_outside .lift e sp p away,d.memory]
  refine ⟨⟨e.pc,?_,?_,?_,e.destination.trans (d.output.trans v.output),e.link,?_,e.live⟩,?_⟩
  · rw [show (liftedEntry s).regs.get .rsp = _ from e.stack,sp]
  · exact e.first.trans (d.input.trans v.input)
  · exact e.result.trans (d.target.trans v.stack)
  · intro p outside
    exact (same p (mt (c.slot_inside p) outside)).trans (v.outside p (mt (c.saved_inside p) outside))
  · intro p h
    exact same p (fun bad => c.slot_saved p ⟨bad,h⟩)

theorem Invocation.lift_invocation {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    LiftX.X86_64.Invocation (liftBase base) a (liftedEntry s) :=
  c.lift_child c.lift_path c.lift_ready.1

end Crypto.Secp256k1.Decompress.X86_64
