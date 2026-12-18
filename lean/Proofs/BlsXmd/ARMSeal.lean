import Proofs.BlsXmd.ARMExpand
import Proofs.BlsXmd.ARMTagTest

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

open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

variable {msg : Input p p.msg} {dst : Input p p.dst}

structure Intro (p : Plan c) (msg : Input p p.msg) (s : CPU) : Prop where
  stable : Stable p s
  output : Published p s.mem 0
  register : s.readReg64 .x19 = msg.region.base
  message : msg.Encoded s

structure TagReady (p : Plan c) (msg : Input p p.msg) (s : CPU) : Prop extends Intro p msg s where
  pc : s.pc = addr c.base 192
  size : s.readReg64 .x25 = BitVec.ofNat 64 (tag p.dst).size
  data : Holds s.mem (addr p.work.base 72) (tag p.dst)

def Plan.tagPC (p : Plan c) :=
  if p.dst.size ≤ 255 then addr c.base 164 else addr c.base 76

structure TagStart (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (s : CPU) : Prop extends Intro p msg s where
  pc : s.pc = p.tagPC
  src : s.readReg64 .x24 = dst.ptr
  size : s.readReg64 .x25 = BitVec.ofNat 64 p.dst.size
  data : dst.Encoded s

theorem Intro.store (h : Intro p msg s) (stable : Stable p t)
    (reg : t.readReg64 .x19 = s.readReg64 .x19)
    (w : Writes s.mem t.mem (addr p.work.base i) n) (fit : i+n ≤ p.work.bytes) :
    Intro p msg t :=
  ⟨stable,h.output.store w fit,reg.trans h.register,h.message.store w fit⟩

theorem Intro.hash (h : Intro p msg (c.cpu s)) (run : c.Call s t site a events) :
    Intro p msg (c.cpu t) :=
  ⟨h.stable.returned run,h.output.hash h.stable run,(kept_reg run 1).trans h.register,
    h.message.hash h.stable run⟩

theorem seal_frame (s : CPU) :
    ∃ m, Writes s.mem m (s.readReg64 .x22+64+s.readReg64 .x25) 1 ∧
      Writes m (sealState s).mem (s.readReg64 .x22+328) 8 :=
  ⟨_,Writes.byte _ _ ((s.readReg64 .x25).truncate 8),
    Writes.word _ _ (s.readReg64 .x25+1)⟩

theorem TagReady.seal (r : TagReady p msg s) (loaded : (c.code .worker).CodeLoaded s.mem) :
    c.Local s (sealEvents s) (sealState s) ∧ Frame p s (sealState s) ∧ Sealed p msg (sealState s) := by
  have g := r.stable
  have cap := p.bound
  have len := tag_length p.dst
  have write := g.rights.store p.window.valid p.window.workHeld
  have slot : s.readReg64 .x22+64 = addr p.work.base 72 := by
    rw [g.work,Plan.buf,addr,BitVec.add_assoc];rfl
  have suffixAt : s.readReg64 .x22+64+s.readReg64 .x25 =
      addr p.work.base (72+(tag p.dst).size) := by
    rw [slot,r.size,addr,BitVec.add_assoc,← BitVec.ofNat_add];rfl
  have count : s.readReg64 .x22+328 = addr p.work.base 336 := by
    rw [g.work,Plan.buf,addr,BitVec.add_assoc];rfl
  have fit : 72+(tag p.dst).size+1 ≤ p.work.bytes := by omega
  have room : 336+8 ≤ p.work.bytes := by omega
  have a := write _ 1 fit
  have b := write _ 8 room
  rw [← suffixAt,BitVec.add_assoc] at a
  rw [← count] at b
  have live : (sealState s).status = .Running := g.live
  have path := c.fragment (tag_exact c.image).2.2.2 r.pc loaded live
    (seal_step s a b) (seal_events s a b)
  obtain ⟨m,w,v⟩ := seal_frame s
  rw [suffixAt] at w
  rw [count] at v
  have plain : Plain s (sealState s) := ⟨rfl,rfl,rfl,rfl⟩
  have st : Stable p (sealState s) :=
    ⟨g.stack,live,g.len,g.work,g.output,g.data,(g.rights.keep w).keep v⟩
  have frame (z : Region) (sep : z.Disjoint p.work) : Same s.mem (sealState s).mem z :=
    (w.apart p.window.valid fit sep).trans (v.apart p.window.valid room sep)
  obtain ⟨data,size⟩ := seal_data (s := s) p.dst (by rw [slot];exact r.data) r.size
  rw [slot] at data
  rw [count] at size
  refine ⟨path,plain.frame (fun z _ sep _ => frame z sep),⟨st,r.output.same (frame _ p.separate),data,size⟩,
    ?_,r.register,r.message.keep (frame _ msg.work)⟩
  change s.pc+16 = _
  rw [r.pc,addr,BitVec.add_assoc];rfl

#print axioms Intro.store
#print axioms Intro.hash
#print axioms seal_frame
#print axioms TagReady.seal

end Crypto.BlsXmd.ARM64
