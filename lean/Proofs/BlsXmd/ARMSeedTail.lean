import Proofs.BlsXmd.ARMFirst
import Proofs.BlsXmd.ARMLength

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

theorem Tagged.store (g : Tagged p s) (st : Stable p t)
    (w : Writes s.mem t.mem (addr p.work.base j) n) (low : 368 ≤ j) (fit : j+n ≤ p.work.bytes) :
    Tagged p t := by
  have small : p.work.base.toNat+p.work.bytes ≤ 2^64 := p.window.valid
  have sf := p.suffix_size
  exact ⟨st,g.output.store w fit,w.away g.suffix (by omega) (by omega) (by omega),
    (w.word_away (k := 336) (by omega) (by decide) (by omega)).trans g.count⟩

theorem Plan.seed_eq (p : Plan c) : p.seedBytes = withLength p.msg p.n ++ p.suffix :=
  seed_bytes _ _ _

theorem Plan.packet_size (p : Plan c) :
    p.seedBytes.size = 67+p.msg.size+p.suffix.size := Crypto.BlsXmd.seed_size _ _ _

structure Measured (p : Plan c) (s : CPU) : Prop extends Tagged p s where
  pc : s.pc = addr c.base 284
  dest : s.readReg64 .x10 = addr p.work.base (435+p.msg.size)
  src : s.readReg64 .x11 = addr p.work.base 72
  total : s.readReg64 .x12 = BitVec.ofNat 64 p.suffix.size
  data : Holds s.mem p.data (withLength p.msg p.n)

structure Message (p : Plan c) (s : CPU) : Prop extends Tagged p s where
  pc : s.pc = addr c.base 260
  dest : s.readReg64 .x10 = addr p.work.base (432+p.msg.size)
  data : Holds s.mem p.data (zeroBlock ++ p.msg)

theorem Message.length (r : Message p s) (loaded : (c.code .worker).CodeLoaded s.mem) :
    c.Local s (putLenEvents s) (putLenState s) ∧ Frame p s (putLenState s) ∧
    Measured p (putLenState s) := by
  have h := r.stable
  have room := p.bound
  have write := h.rights.store p.window.valid p.window.workHeld
  have a := write (432+p.msg.size) 1 (by omega)
  rw [← r.dest] at a
  have b : s.mem.canWrite (s.readReg64 .x10+1#64) 1 = true := by
    rw [r.dest]
    change s.mem.canWrite (addr (addr p.work.base (432+p.msg.size)) 1) 1 = true
    rw [addr_add];exact write _ 1 (by omega)
  have d : s.mem.canWrite (s.readReg64 .x10+2#64) 1 = true := by
    rw [r.dest]
    change s.mem.canWrite (addr (addr p.work.base (432+p.msg.size)) 2) 1 = true
    rw [addr_add];exact write _ 1 (by omega)
  have count : s.readReg64 .x22+328#64 = addr p.work.base 336 := by
    rw [h.work,Plan.buf,addr,BitVec.add_assoc];rfl
  have read := h.rights.load p.window.valid (fun q hit => .inr (p.window.workHeld q hit)) 336 8 (by omega)
  rw [← count] at read
  have live : (putLenState s).status = .Running := h.live
  have path := c.fragment (seed_exact c.image).2.2 r.pc loaded live
    (putLen_step s a b d read) (putLen_events s a b d read)
  have plain : Plain s (putLenState s) := ⟨rfl,rfl,rfl,rfl⟩
  have w := (put_length s p.n p.length h.len).1
  rw [r.dest] at w
  have fit : 432+p.msg.size+3 ≤ p.work.bytes := by omega
  have st : Stable p (putLenState s) :=
    ⟨h.stack,h.live,h.len,h.work,h.output,h.data,h.rights.keep w⟩
  have tagged := r.toTagged.store st w (by omega) fit
  refine ⟨path,plain.work w fit,tagged,?_,?_,?_,?_,?_⟩
  · change s.pc+24 = _
    rw [r.pc,addr,BitVec.add_assoc];rfl
  · change addr (s.readReg64 .x10) 3 = _
    rw [r.dest,addr_add,show 432+p.msg.size+3 = 435+p.msg.size by omega]
  · change s.readReg64 .x22+64 = _
    rw [h.work,Plan.buf,addr,BitVec.add_assoc];rfl
  · change (putLenState s).mem.read64 (s.readReg64 .x22+328#64) = _
    rw [count];exact tagged.count
  · have bound := p.domain.msg
    apply length_data s p.msg p.data p.n p.length (by omega) h.len _ r.data
    rw [r.dest,p.data_plus,show 368+(64+p.msg.size) = 432+p.msg.size by omega]

theorem Measured.seal (r : Measured p s) (loaded : (c.code .worker).CodeLoaded s.mem) :
    let t := copied false s p.suffix.size
    c.Local s (copyLog false s p.suffix.size) t ∧ Frame p s t ∧ SeedReady p t := by
  have len := p.suffix_size
  have room := p.bound
  have cap := p.domain.msg
  have fit : 435+p.msg.size+p.suffix.size ≤ p.work.bytes := by omega
  have args := r.stable.copy_suffix r.src r.dest r.total (by omega) fit
  obtain ⟨path,prev⟩ := c.copy .seed args r.pc loaded r.stable.live
  change Prefix false s (copied false s p.suffix.size) p.suffix.size p.suffix.size at prev
  have w := prev.frame
  rw [r.dest] at w
  have g := r.toTagged.store (r.stable.copied prev) w (by omega) fit
  refine ⟨path,(copy_plain false s _).work w fit,g,?_,?_,?_⟩
  · rw [prev.finish,r.pc,addr,BitVec.add_assoc];rfl
  · have sz := length_size p.msg p.n
    have left := w.away (k := 368) r.data (by omega) (by omega) (by omega)
    have right := prev.copy (a := p.suffix) (by
      change Holds s.mem (s.readReg64 .x11) _
      rw [r.src];exact r.suffix)
    rw [r.dest] at right
    rw [p.seed_eq]
    apply Holds.append left
    rw [sz,addr_add,show 368+(67+p.msg.size) = 435+p.msg.size by omega]
    exact right
  · rw [prev.dest,toAddr,r.dest,addr_add,p.packet_size,p.data_plus]
    congr 1
    omega

#print axioms Tagged.store
#print axioms Plan.seed_eq
#print axioms Plan.packet_size
#print axioms Message.length
#print axioms Measured.seal

end Crypto.BlsXmd.ARM64
