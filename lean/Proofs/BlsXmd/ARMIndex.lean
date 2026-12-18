import Proofs.BlsXmd.ARMLoopFrame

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

def Plan.front (p : Plan c) (i : Nat) := previous p.seed p.suffix i ++ i2osp (i+1) 1

theorem Plan.front_size (p : Plan c) (i : Nat) : (p.front i).size = 33 := by
  rw [Plan.front,ByteArray.size_append,previous_size p.seed_size,i2osp_size]

theorem Plan.buf_plus (p : Plan c) (j : Nat) :
    addr p.buf j = addr p.work.base (8+j) := addr_add _ _ _

theorem Plan.data_plus (p : Plan c) (j : Nat) :
    addr p.data j = addr p.work.base (368+j) := addr_add _ _ _

structure Indexed (p : Plan c) (s : CPU) (i : Nat) : Prop extends Progress p s i where
  pc : s.pc = addr c.base 384
  payload : Holds s.mem p.data (p.front i)
  dest : s.readReg64 .x10 = addr p.work.base 401
  source : s.readReg64 .x11 = addr p.work.base 72
  count : s.readReg64 .x12 = BitVec.ofNat 64 p.suffix.size

theorem index_frame (s : CPU) : Writes s.mem (indexState s).mem (s.readReg64 .x26+32) 1 :=
  Writes.byte s.mem _ ((s.readReg64 .x27).truncate 8)

theorem RoundStart.indexed (h : RoundStart p s i) (loaded : (c.code .worker).CodeLoaded s.mem) :
    c.Local s (indexEvents s) (indexState s) ∧ Frame p s (indexState s) ∧
      Indexed p (indexState s) i := by
  have g := h.stable
  have room := p.bound
  have dst : s.readReg64 .x26+32#64 = addr p.work.base 400 := by
    rw [g.data,Plan.data,addr,BitVec.add_assoc];rfl
  have count : s.readReg64 .x22+328#64 = addr p.work.base 336 := by
    rw [g.work,Plan.buf,addr,BitVec.add_assoc];rfl
  have a := g.rights.store p.window.valid p.window.workHeld 400 1 (by omega)
  have b := g.rights.load p.window.valid (fun q hit => .inr (p.window.workHeld q hit)) 336 8 (by omega)
  rw [← dst] at a
  rw [← count] at b
  have live : (indexState s).status = .Running := g.live
  have path := c.fragment (block_exact c.image).2.1 h.pc loaded live
    (index_step s a b) (index_events s a b)
  have writes := index_frame s
  have eq : s.readReg64 .x26+32 = addr p.work.base 400 := dst
  rw [eq] at writes
  have space : 400+1 ≤ p.work.bytes := by omega
  have material := h.material.store writes space (by decide)
  have plain : Plain s (indexState s) := ⟨rfl,rfl,rfl,rfl⟩
  have stable : Stable p (indexState s) :=
    ⟨g.stack,live,g.len,g.work,g.output,g.data,g.rights.keep writes⟩
  have start : Holds s.mem (s.readReg64 .x26) (Crypto.BlsXmd.previous p.seed p.suffix i) := by
    rw [g.data];exact h.previous
  refine ⟨path,plain.work writes space,
    ⟨stable,material,h.output.store writes space,h.active,h.counter,h.position⟩,?_,?_,?_,?_,?_⟩
  · change s.pc+16 = _
    rw [h.pc,addr,BitVec.add_assoc];rfl
  · have data := index_data i (previous_size p.seed_size p.suffix i) start h.counter
    rw [g.data] at data
    exact data
  · change s.readReg64 .x26+33 = _
    rw [g.data,Plan.data,addr,BitVec.add_assoc];rfl
  · change s.readReg64 .x22+64 = _
    rw [g.work,Plan.buf,addr,BitVec.add_assoc];rfl
  · change (indexState s).mem.read64 (s.readReg64 .x22+328#64) = _
    rw [count];exact material.count

theorem Indexed.copied (h : Indexed p s i) (loaded : (c.code .worker).CodeLoaded s.mem) :
    let t := Crypto.BlsXmd.ARM64.copied false s p.suffix.size
    c.Local s (copyLog false s p.suffix.size) t ∧ Frame p s t ∧ BlockReady p t i := by
  have len := p.suffix_size
  have cap := p.bound
  have room : 401+p.suffix.size ≤ p.work.bytes := by omega
  have args := h.stable.copy_suffix h.source h.dest h.count (by decide) room
  obtain ⟨path,prev⟩ := c.copy .block args h.pc loaded h.stable.live
  change Prefix false s (Crypto.BlsXmd.ARM64.copied false s p.suffix.size) p.suffix.size p.suffix.size at prev
  have writes := prev.frame
  rw [h.dest] at writes
  have plain := copy_plain false s p.suffix.size
  have stable := h.stable.copied prev
  refine ⟨path,plain.work writes room,
    ⟨stable,h.material.store writes room (by omega),h.output.store writes room,h.active,
    (prev.other .x27 (by decide) (by decide) (by decide) (by decide)).trans h.counter,
    (prev.other .x28 (by decide) (by decide) (by decide) (by decide)).trans h.position⟩,
    ?_,?_,?_⟩
  · rw [prev.finish,h.pc,addr,BitVec.add_assoc];rfl
  · have front := writes.away (k := 368) h.payload (by rw [p.front_size];omega)
      (by rw [p.front_size];decide) (by omega)
    have tag := prev.copy (a := p.suffix) (by
      change Holds s.mem (s.readReg64 .x11) _
      rw [h.source];exact h.material.suffix)
    rw [h.dest] at tag
    apply Holds.append front
    rw [p.front_size,addr_add]
    exact tag
  · rw [prev.dest,toAddr,h.dest,addr_add,p.pre_size,Plan.data,addr_add]
    rw [show 401+p.suffix.size = 368+(33+p.suffix.size) by omega]

#print axioms Plan.front_size
#print axioms Plan.buf_plus
#print axioms Plan.data_plus
#print axioms index_frame
#print axioms RoundStart.indexed
#print axioms Indexed.copied

end Crypto.BlsXmd.ARM64
