import Proofs.BlsXmd.ARMInput

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.ARM64.SHA (PreservedVectors)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat}
  {site : HashSite} {events : List InstructionObservation} {a : ByteArray}

open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)

variable {msg : Input p p.msg}

structure Reading (p : Plan c) (msg : Input p p.msg) (s : CPU) : Prop extends Tagged p s where
  pc : s.pc = addr c.base 240
  message : msg.Encoded s
  zeros : Holds s.mem p.data zeroBlock
  src : s.readReg64 .x11 = msg.ptr
  dest : s.readReg64 .x10 = addr p.work.base 432
  msgLen : s.readReg64 .x12 = BitVec.ofNat 64 p.msg.size

theorem Padded.load (r : Padded p msg s) (loaded : (c.code .worker).CodeLoaded s.mem) :
    c.Local s (messageEvents s) (messageState s) ∧ Frame p s (messageState s) ∧
    Reading p msg (messageState s) := by
  have h := r.stable
  obtain ⟨off,len⟩ := msg.words h.rights
  rw [← r.register] at off len
  have live : (messageState s).status = .Running := h.live
  have path := c.fragment (seed_exact c.image).2.1 r.pc loaded live
    (message_step s off len) (message_events s off len)
  have plain : Plain s (messageState s) := ⟨rfl,rfl,rfl,rfl⟩
  have stable : Stable p (messageState s) := ⟨h.stack,live,h.len,h.work,h.output,h.data,h.rights⟩
  have enc : EncodedByteList s.mem msg.region.base msg.list := r.message
  refine ⟨path,plain.unchanged rfl,⟨stable,r.output,r.suffix,r.count⟩,?_,r.message,r.zeros,?_,?_,?_⟩
  · change s.pc+12 = _
    rw [r.pc,addr,BitVec.add_assoc];rfl
  · change s.readReg64 .x19+s.mem.read64 (s.readReg64 .x19+8#64) = _
    rw [r.register,enc.offset];rfl
  · change s.readReg64 .x26+64 = _
    rw [h.data,Plan.data,addr,BitVec.add_assoc];rfl
  · change s.mem.read64 (s.readReg64 .x19+16#64) = _
    rw [r.register];exact enc.count

theorem Reading.copy (r : Reading p msg s) (loaded : (c.code .worker).CodeLoaded s.mem) :
    let t := copied false s p.msg.size
    c.Local s (copyLog false s p.msg.size) t ∧ Frame p s t ∧ Message p t := by
  have room := p.bound
  have bound := p.domain.msg
  have fit : 432+p.msg.size ≤ p.work.bytes := by omega
  have args := msg.copy r.stable false r.src r.dest r.msgLen fit
  obtain ⟨path,prev⟩ := c.copy .message args r.pc loaded r.stable.live
  change Prefix false s (copied false s p.msg.size) p.msg.size p.msg.size at prev
  have w := prev.frame
  rw [r.dest] at w
  have tag := r.toTagged.store (r.stable.copied prev) w (by decide) fit
  refine ⟨path,(copy_plain false s _).work w fit,tag,?_,?_,?_⟩
  · rw [prev.finish,r.pc,addr,BitVec.add_assoc];rfl
  · rw [prev.dest,toAddr,r.dest,addr_add]
  · have left := w.away (k := 368) r.zeros (.inl (by decide)) (by decide) (by omega)
    have right := r.message.copied (dst := false) r.src prev
    rw [r.dest] at right
    apply Holds.append left
    rw [addr_add];exact right

def SeedLog (p : Plan c) (msg : Input p p.msg) (events : List InstructionObservation) : Prop :=
  ∃ s t u v w,
    Sealed p msg s ∧ Padded p msg t ∧ Reading p msg u ∧ Message p v ∧ Measured p w ∧
    events = padEvents s ++ messageEvents t ++ copyLog false u p.msg.size ++ putLenEvents v ++
      copyLog false w p.suffix.size

theorem Sealed.prepare (r : Sealed p msg s) (loaded : (c.code .worker).CodeLoaded s.mem) :
    ∃ t log, c.Local s log t ∧ Frame p s t ∧ SeedReady p t ∧ SeedLog p msg log := by
  obtain ⟨a,f,padded⟩ := r.pad loaded
  obtain ⟨b,g,reading⟩ := padded.load (a.keeps_code loaded)
  have first := a.append b
  obtain ⟨d,h,message⟩ := reading.copy (first.keeps_code loaded)
  have second := first.append d
  obtain ⟨e,k,measured⟩ := message.length (second.keeps_code loaded)
  have third := second.append e
  obtain ⟨v,l,ready⟩ := measured.seal (third.keeps_code loaded)
  exact ⟨_,_,third.append v,(((f.trans g).trans h).trans k).trans l,ready,s,_,_,_,_,
    r,padded,reading,message,measured,rfl⟩

theorem SeedLog.length (log : SeedLog p msg events) :
    events.length = 16+4*p.msg.size+4*p.suffix.size := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := log
  simp only [List.length_append,copyLog,event_count]
  change 5+3+(1+4*p.msg.size)+6+(1+4*p.suffix.size) = _
  omega

#print axioms Padded.load
#print axioms Reading.copy
#print axioms Sealed.prepare
#print axioms SeedLog.length

end Crypto.BlsXmd.ARM64
