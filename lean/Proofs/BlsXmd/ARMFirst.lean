import Proofs.BlsXmd.ARMLoopPublic
import Proofs.BlsXmd.ARMTransfer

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

def Plan.seedBytes (p : Plan c) := seedInput p.msg p.dst p.n

structure Tagged (p : Plan c) (s : CPU) : Prop where
  stable : Stable p s
  output : Published p s.mem 0
  suffix : Holds s.mem (addr p.work.base 72) p.suffix
  count : s.mem.read64 (addr p.work.base 336) = BitVec.ofNat 64 p.suffix.size

structure SeedReady (p : Plan c) (s : CPU) : Prop extends Tagged p s where
  pc : s.pc = addr c.base 304
  payload : Holds s.mem p.data p.seedBytes
  cursor : s.readReg64 .x10 = addr p.data p.seedBytes.size

structure Seeded (p : Plan c) (s : CPU) : Prop where
  stable : Stable p s
  output : Published p s.mem 0
  material : Material p s.mem
  pc : s.pc = addr c.base 336

theorem SeedReady.prepared (r : SeedReady p s) :
    Prepared c.sc c.image.fast c.image c.base s .seed p.work p.seedBytes := by
  have h := r.stable
  refine ⟨?_,(fits_seed p.domain p.n).monotone p.workspaceFits,h.rights,r.pc,h.live,
    h.work,count_hash _ (by decide) ?_,?_⟩
  · rw [h.stack];exact p.window
  · rw [h.data];exact r.cursor
  · rw [h.work,p.buf_data];exact r.payload

theorem SeedReady.after (r : SeedReady p (c.cpu s))
    (run : c.Call s t .seed p.seedBytes events) : Seeded p (c.cpu t) := by
  have stable := r.stable.returned run
  obtain ⟨pc,_,_,data,_⟩ := run.returned
  have pos : s.readReg64 .x22 + HashSite.seed.result.zeroExtend 64 = p.buf := by
    have work : s.readReg64 .x22 = p.buf := r.stable.work
    rw [work,HashSite.result];simp
  rw [pos] at data
  have cap := p.bound
  have sf := p.suffix_size
  have keep := call_slice r.stable run
  simp only [HashSite.outOff] at keep
  have valid := p.window.valid
  exact ⟨stable,r.output.hash r.stable run,⟨data,
    r.suffix.slice valid (by omega) (keep _ _ (by omega) (by omega)),
    (read_slice (i := 336) valid (by omega) (keep _ _ (by omega) (by omega))).trans r.count⟩,pc⟩

theorem SeedReady.hash (r : SeedReady p (c.cpu s)) (loaded : ReadyCode c s) :
    ∃ t trace, c.Path s trace t ∧ Frame p (c.cpu s) (c.cpu t) ∧
      Seeded p (c.cpu t) ∧ HashLog p .seed p.seedBytes.size trace := by
  obtain ⟨out,log,full,run⟩ := c.invoke r.prepared loaded
  exact ⟨out,log,full,call_frame r.stable run,r.after run,s,out,p.seedBytes,run,
    r.pc,r.stable.stack,r.stable.work,rfl,r.prepared.fits.bounded⟩

theorem Seeded.start (r : Seeded p s) (loaded : (c.code .worker).CodeLoaded s.mem) :
    c.Local s (beginBlockEvents s) (beginBlockState s) ∧ Frame p s (beginBlockState s) ∧
      RoundStart p (beginBlockState s) 0 := by
  have h := r.stable
  have cap := p.bound
  have read := h.rights.load p.window.valid (fun q g => .inr (p.window.workHeld q g))
  have write := h.rights.store p.window.valid p.window.workHeld
  have a0 : s.mem.canRead (s.readReg64 .x22) 8 = true := by
    rw [h.work];exact read 8 8 (by omega)
  have a1 : s.mem.canRead (s.readReg64 .x22+8#64) 8 = true := by
    rw [h.work,Plan.buf,addr,BitVec.add_assoc];exact read 16 8 (by omega)
  have a2 : s.mem.canRead (s.readReg64 .x22+16#64) 8 = true := by
    rw [h.work,Plan.buf,addr,BitVec.add_assoc];exact read 24 8 (by omega)
  have a3 : s.mem.canRead (s.readReg64 .x22+24#64) 8 = true := by
    rw [h.work,Plan.buf,addr,BitVec.add_assoc];exact read 32 8 (by omega)
  have a4 : s.mem.canWrite (s.readReg64 .x22+360#64) 8 = true := by
    rw [h.work,Plan.buf,addr,BitVec.add_assoc];exact write 368 8 (by omega)
  have a5 : s.mem.canWrite (s.readReg64 .x22+368#64) 8 = true := by
    rw [h.work,Plan.buf,addr,BitVec.add_assoc];exact write 376 8 (by omega)
  have a6 : s.mem.canWrite (s.readReg64 .x22+376#64) 8 = true := by
    rw [h.work,Plan.buf,addr,BitVec.add_assoc];exact write 384 8 (by omega)
  have a7 : s.mem.canWrite (s.readReg64 .x22+384#64) 8 = true := by
    rw [h.work,Plan.buf,addr,BitVec.add_assoc];exact write 392 8 (by omega)

  have live : (beginBlockState s).status = .Running := h.live
  have path := c.fragment (block_exact c.image).1 r.pc loaded live
    (beginBlock_step s a0 a1 a2 a3 a4 a5 a6 a7) (beginBlock_events s a0 a1 a2 a3 a4 a5 a6 a7)
  have plain : Plain s (beginBlockState s) := ⟨rfl,rfl,rfl,rfl⟩
  have w : Writes s.mem (beginBlockState s).mem (addr p.work.base 368) 32 := by
    rw [begin_memory,h.work,p.buf_data]
    exact transfer_frame s.mem p.buf p.data 4
  have size : 368+32 ≤ p.work.bytes := by omega
  have stable : Stable p (beginBlockState s) :=
    ⟨h.stack,h.live,h.len,h.work,h.output,h.data,h.rights.keep w⟩
  have data := first_data s (a := p.seed) (by rw [h.work];exact r.material.seed) p.seed_size
  rw [h.work,p.buf_data] at data
  refine ⟨path,plain.work w size,⟨stable,r.material.store w size (by decide),r.output.store w size,
    rounds_positive _,rfl,?_⟩,?_,data⟩
  · change 0#64 = BitVec.ofNat 64 (written p.n 0)
    simp [written]
  · change s.pc+32 = _
    rw [r.pc,addr,BitVec.add_assoc];rfl

theorem Seeded.public {d : Context} {q : Plan d}
    (r : Seeded p s) (other : Seeded q t) (same : SamePublic p q) :
    beginBlockEvents s = beginBlockEvents t := by
  simp only [beginBlockEvents,r.pc,other.pc,r.stable.stack,other.stable.stack,
    r.stable.work,other.stable.work,same.sp,same.buffer,same.base]

#print axioms SeedReady.prepared
#print axioms SeedReady.after
#print axioms SeedReady.hash
#print axioms Seeded.start
#print axioms Seeded.public

end Crypto.BlsXmd.ARM64
