import Proofs.BlsXmd.ARMShort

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

def domainRegion (c : Context) : Region := ⟨addr c.base 39424,17⟩

structure Literal (p : Plan c) (s : CPU) : Prop where
  valid : (domainRegion c).Valid
  held : ∀ q, (domainRegion c).Contains q → c.sc.shared q
  apart : (domainRegion c).Disjoint p.work
  data : Holds s.mem (domainRegion c).base oversizeDstPrefix

structure Prefixed (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (s : CPU) : Prop extends Intro p msg s where
  pc : s.pc = addr c.base 104
  src : s.readReg64 .x24 = dst.ptr
  size : s.readReg64 .x25 = BitVec.ofNat 64 p.dst.size
  count : s.readReg64 .x12 = BitVec.ofNat 64 p.dst.size
  dest : s.readReg64 .x10 = addr p.work.base 385
  literal : Holds s.mem p.data oversizeDstPrefix
  data : dst.Encoded s

theorem prefix_frame (s : CPU) :
    Writes s.mem (prefixState s).mem (s.readReg64 .x26) 17 := by
  rw [prefix_memory]
  exact (transfer_frame s.mem (s.pc+39348) (s.readReg64 .x26) 2).join
    (Writes.byte _ (addr (s.readReg64 .x26) (8*2)) _)

theorem TagStart.prefixed (r : TagStart p msg dst s) (big : 255 < p.dst.size)
    (lit : Literal p s) (loaded : (c.code .worker).CodeLoaded s.mem) :
    c.Local s (prefixEvents s) (prefixState s) ∧ Frame p s (prefixState s) ∧
    Prefixed p msg dst (prefixState s) := by
  have g := r.stable
  have cap := p.bound
  have pc := r.pc
  rw [Plan.tagPC,if_neg (by omega)] at pc
  have input : s.pc+39348 = (domainRegion c).base := by
    rw [pc,addr,BitVec.add_assoc];rfl
  have read := g.rights.load lit.valid (fun q hit => .inl (lit.held q hit))
  have write := g.rights.store p.window.valid p.window.workHeld
  have a0 : s.mem.canRead (s.pc+39348#64) 8 = true := by
    have grant := read 0 8 (by change _ ≤ 17;decide)
    simpa [pc,addr,domainRegion,BitVec.add_assoc] using grant
  have a1 : s.mem.canRead (s.pc+39356#64) 8 = true := by
    have grant := read 8 8 (by change _ ≤ 17;decide)
    simpa [pc,addr,domainRegion,BitVec.add_assoc] using grant
  have a2 : s.mem.canRead (s.pc+39364#64) 1 = true := by
    have grant := read 16 1 (by change _ ≤ 17;decide)
    simpa [pc,addr,domainRegion,BitVec.add_assoc] using grant
  have a3 : s.mem.canWrite (s.readReg64 .x26) 8 = true := by
    rw [g.data];exact write 368 8 (by omega)
  have a4 : s.mem.canWrite (s.readReg64 .x26+8#64) 8 = true := by
    rw [g.data,Plan.data,addr,BitVec.add_assoc];exact write 376 8 (by omega)
  have a5 : s.mem.canWrite (s.readReg64 .x26+16#64) 1 = true := by
    rw [g.data,Plan.data,addr,BitVec.add_assoc];exact write 384 1 (by omega)

  have live : (prefixState s).status = .Running := g.live
  have run := c.fragment (tag_exact c.image).1 pc loaded live
    (prefix_step s a0 a1 a2 a3 a4 a5) (prefix_events s a0 a1 a2 a3 a4 a5)
  have w := prefix_frame s
  rw [g.data] at w
  have st : Stable p (prefixState s) :=
    ⟨g.stack,live,g.len,g.work,g.output,g.data,g.rights.keep w⟩
  have plain : Plain s (prefixState s) := ⟨rfl,rfl,rfl,rfl⟩
  have fit : 368+17 ≤ p.work.bytes := by omega
  have sep : ∀ j < 16, s.pc+39348+16 ≠ addr (s.readReg64 .x26) j := by
    intro j hj eq
    rw [input,g.data] at eq
    have last := caller_region_contains_offset _ lit.valid 16 (by change 16 < 17;decide)
    have dest := part_mem p.window.valid 368 17 fit j (by omega)
    exact lit.apart _ ⟨last,eq.symm ▸ dest⟩
  have data := prefix_data s (by rw [input];exact lit.data) sep
  rw [g.data] at data
  refine ⟨run,plain.work (i := 368) w fit,r.toIntro.store st rfl (i := 368) w fit,
    ?_,r.src,r.size,r.size,?_,data,r.data.store (i := 368) w fit⟩
  · change s.pc+28 = _
    rw [pc,addr,BitVec.add_assoc];rfl
  · change s.readReg64 .x26+17 = _
    rw [g.data,Plan.data,addr,BitVec.add_assoc];rfl

def Plan.longInput (p : Plan c) := oversizeDstPrefix ++ p.dst

theorem Prefixed.copy (r : Prefixed p msg dst s) (loaded : (c.code .worker).CodeLoaded s.mem) :
    let t := copied true s p.dst.size
    c.Local s (copyLog true s p.dst.size) t ∧ Frame p s t ∧ Intro p msg t ∧
      Prepared c.sc c.image.fast c.image c.base t .dst p.work p.longInput := by
  have fit := p.bound.2
  have small := p.domain.dst
  have args := dst.copy r.stable true r.src r.dest r.count fit
  obtain ⟨path,prev⟩ := c.copy .oversize args r.pc loaded r.stable.live
  change Prefix true s (copied true s p.dst.size) p.dst.size p.dst.size at prev
  have w := prev.frame
  rw [r.dest] at w
  have st := r.stable.copied prev
  have left := w.away (k := 368) r.literal (.inl (by decide)) (by decide) (by omega)
  have right := r.data.copied (dst := true) r.src prev
  rw [r.dest] at right
  refine ⟨path,(copy_plain true s _).work w fit,r.toIntro.store st
    (prev.other .x19 (by decide) (by decide) (by decide) (by decide)) w fit,?_,
    (fits_dst p.domain).monotone p.workspaceFits,st.rights,?_,st.live,st.work,
    count_dst p.dst ((prev.other .x25 (by decide) (by decide) (by decide) (by decide)).trans r.size),?_⟩
  · rw [st.stack];exact p.window
  · rw [prev.finish,r.pc,addr,BitVec.add_assoc];rfl
  · rw [st.work,p.buf_data]
    apply Holds.append left
    rw [addr_add];exact right

#print axioms prefix_frame
#print axioms TagStart.prefixed
#print axioms Prefixed.copy

end Crypto.BlsXmd.ARM64
