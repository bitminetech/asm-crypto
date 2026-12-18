import Proofs.BlsXmd.ARMOutputCode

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

def Plan.outputLog (p : Plan c) (i : Nat) :=
  copyEvents (addr c.base 464) p.sp (addr p.work.base 40)
    (addr p.uniform.base (24+written p.n i)) (amount p.n i) (amount p.n i)

def Plan.nextPC (p : Plan c) (i : Nat) :=
  if i+1 < rounds p.n then addr c.base 492 else addr c.base 564

def Plan.publishLog (p : Plan c) (i : Nat) :=
  clipEvents (addr c.base 436) p.sp ++ p.outputLog i ++
  doneEvents (addr c.base 484) p.sp (p.nextPC i)

structure Written (p : Plan c) (s : CPU) (i : Nat) : Prop where
  stable : Stable p s
  material : Material p s.mem
  output : Published p s.mem (i+1)
  active : i < rounds p.n
  counter : s.readReg64 .x27 = BitVec.ofNat 64 (i+1)
  position : s.readReg64 .x28 = BitVec.ofNat 64 (written p.n (i+1))
  digest : Holds s.mem (addr p.work.base 40) (sha (p.pre i))

theorem Plan.output_room (p : Plan c) (i : Nat) :
    24+written p.n i+amount p.n i ≤ p.uniform.bytes := by
  rw [Nat.add_assoc,← copy_count]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left p.n _) 24) p.capacity

theorem OutputReady.commit (h : OutputReady p s i)
    (path : Prefix false s t (amount p.n i) (amount p.n i)) :
    Published p t.mem (i+1) := by
  have w := path.frame
  rw [h.dest] at w
  have fit := p.output_room i
  have lim : p.uniform.base.toNat+p.uniform.bytes ≤ 2^64 := p.valid
  have size := p.emitted_size i
  have saved (j : Nat) (hj : j ≤ 16) :
      t.mem.read64 (addr p.uniform.base j) = s.mem.read64 (addr p.uniform.base j) :=
    w.word_away (by omega) (by omega) (by omega)
  have base := saved 0 (by decide)
  simp [addr] at base
  refine ⟨base.trans h.output.size,(saved 8 (by decide)).trans h.output.offset,
    (saved 16 (by decide)).trans h.output.count,?_⟩
  have prior := w.away (k := 24) h.output.bytes (by omega) (by omega) (by omega)
  rw [p.advance]
  apply Holds.append prior
  have next := h.digest.take (amount p.n i)
  have sub : Holds s.mem (s.readReg64 (source false))
      ((sha (p.pre i)).extract 0 (amount p.n i)) := by
    change Holds s.mem (s.readReg64 .x11) _
    rw [h.src];exact next
  have copy := Prefix.copy (out := t) (by rw [amount_size];exact path) sub
  rw [h.dest] at copy
  rw [size,addr_add]
  exact copy

theorem OutputReady.copy (h : OutputReady p s i) (loaded : (c.code .worker).CodeLoaded s.mem) :
    ∃ t, c.Local s (p.outputLog i) t ∧ Frame p s t ∧ Written p t i ∧ t.pc = addr c.base 484 := by
  obtain ⟨path,prev⟩ := c.copy .output h.args h.pc loaded h.stable.live
  let out := copied false s (amount p.n i)
  change Prefix false s out (amount p.n i) (amount p.n i) at prev
  have w := prev.frame
  rw [h.dest] at w
  have same := w.apart p.valid (p.output_room i) (r := p.work) (fun q g => p.separate q g.symm)
  have sz := hash_size (p.pre i)
  have bound := p.bound
  have eq : copyLog CopySite.output.tag s (amount p.n i) = p.outputLog i := by
    simp only [copyLog,CopySite.tag,source,Bool.false_eq_true,if_false,h.pc,h.stable.stack,h.src,h.dest]
    rfl
  rw [eq] at path
  refine ⟨out,path,(copy_plain false s _).out w (p.output_room i),
    ⟨h.stable.copied prev,h.material.same same,h.commit prev,h.active,
     (prev.other .x27 (by decide) (by decide) (by decide) (by decide)).trans h.counter,
     (prev.other .x28 (by decide) (by decide) (by decide) (by decide)).trans h.position,
     same.bytes p.window.valid h.digest (by omega)⟩,?_⟩
  rw [prev.finish,h.pc,addr,BitVec.add_assoc];rfl

theorem Hashed.publish (h : Hashed p s i) (loaded : (c.code .worker).CodeLoaded s.mem) :
    ∃ t, c.Local s (p.publishLog i) t ∧ Frame p s t ∧ Written p t i ∧ t.pc = p.nextPC i := by
  obtain ⟨clip,f,ready⟩ := h.clip loaded
  obtain ⟨mid,copy,g,w,pc⟩ := ready.copy (clip.keeps_code loaded)
  have done := continue_pc mid p.n i p.length w.stable.len w.position
  have next : (tested mid).pc = p.nextPC i := by
    rw [done,pc,Plan.nextPC,addr,BitVec.add_assoc]
    split <;> rfl
  have eq := done_events mid
  rw [next,pc,w.stable.stack] at eq
  have live : (tested mid).status = .Running := w.stable.live
  have finish := c.fragment (block_exact c.image).2.2.2 pc
    (copy.keeps_code (clip.keeps_code loaded)) live (done_step mid) eq
  have plain : Plain mid (tested mid) := ⟨rfl,rfl,rfl,rfl⟩
  have x := w.stable
  have st : Stable p (tested mid) := ⟨x.stack,live,x.len,x.work,x.output,x.data,x.rights⟩
  exact ⟨_,(clip.append copy).append finish,(f.trans g).trans (plain.unchanged rfl),
    ⟨st,w.material,w.output,w.active,w.counter,w.position,w.digest⟩,next⟩

#print axioms Plan.output_room
#print axioms OutputReady.commit
#print axioms OutputReady.copy
#print axioms Hashed.publish

end Crypto.BlsXmd.ARM64
