import Proofs.BlsXmd.RISCVOutputCode

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsXmd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction Width Branch Memory)
open Crypto.Poly1305.RISCV64 (Op checkFragment fragment_replay Replay execute CodeGrants
  loaded DataGrants)
open Crypto.HMACSHA256.RISCV64 (enterCode returnCode enteredFrame restoredFrame)

open Crypto.Poly1305.RISCV64 (observations dataEvents data_grants_of_events)
open Crypto.RISCV64 (reg_zero reg_put reg_write memory_write pc_write reg_advance pc_advance)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_ne addr_succ Writes Holds)
open Crypto.ARM64.Imported (canRead_write8 canWrite_write8 perm_write8 cells_write8_outside read8_write8)


open Crypto.RISCV64 (CallerEntry CallResult FrameResult ImageExecution PermittedPath callCode
  callSteps call_instruction_count callerInput callerOutput callerStack callerImage callBorrow
  BorrowAgreement MemorySchedule memoryEvent accessTrace SamePublicCall)
open Crypto.HMACSHA256.RISCV64 (ShaCode ShaResources establish_sha_entry shaInstructionEvents
  sha_instruction_events_public sha_events_flatten ScopedPermissions)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.RISCV64.SailPort
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restrictMem restricted_scope
  restricted_read64 restricted_read8 restricted_read restricted_write restricted_exec)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Kzg.Challenge.RISCV64 (restore_replay)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside
  regionSlice_valid regionSlices_disjoint)
open Crypto.BlsXmd.ARM64 (part_mem part_byte Same)

open Crypto.BlsXmd.ARM64 (addr_aligned)
open Crypto.RISCV64 (entryStack)



variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat} {dst : Bool}
  {site : HashSite} {events trace : Events} {a : ByteArray}

open Crypto.BlsXmd.ARM64 (append_byte trunc_nat read_word)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)
def Plan.outputLog (p : Plan c) (i : Nat) :=
  copyEvents (addr c.base 478) (addr p.work.base 40)
    (addr p.uniform.base (24+written p.n i)) (amount p.n i)

def Plan.nextPC (p : Plan c) (i : Nat) :=
  if i+1 < rounds p.n then addr c.base 504 else addr c.base 572

def Plan.publishLog (p : Plan c) (i : Nat) :=
  p.clipLog i ++ p.outputLog i ++
  [[.fetch (addr c.base 500) 4]]

structure Written (p : Plan c) (s : CPU) (i : Nat) : Prop where
  stable : Stable p s
  material : Material p s.mem
  output : Published p s.mem (i+1)
  active : i < rounds p.n
  counter : s.reg 25#5 = BitVec.ofNat 64 (i+1)
  position : s.reg 26#5 = BitVec.ofNat 64 (written p.n (i+1))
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
  have sub : Holds s.mem (s.reg (source false))
      ((sha (p.pre i)).extract 0 (amount p.n i)) := by
    change Holds s.mem (s.reg 7#5) _
    rw [h.src];exact next
  have copy := Prefix.copy (out := t) (by rw [amount_size];exact path) sub
  rw [h.dest] at copy
  rw [size,addr_add]
  exact copy

theorem OutputReady.copy (h : OutputReady p s i) (loaded : c.Ready s) :
    ∃ t, c.Local s (p.outputLog i) t ∧ Frame p s t ∧ Written p t i ∧ t.pc = addr c.base 500 := by
  obtain ⟨path,prev⟩ := c.copy .output h.args h.pc loaded
  let out := copied false s (amount p.n i)
  change Prefix false s out (amount p.n i) (amount p.n i) at prev
  have w := prev.frame
  rw [h.dest] at w
  have same := w.apart p.valid (p.output_room i) (r := p.work) (fun q g => p.separate q g.symm)
  have sz := hash_size (p.pre i)
  have bound := p.bound
  have eq : copyLog CopySite.output.tag s (amount p.n i) = p.outputLog i := by
    simp only [copyLog,CopySite.tag,source,Bool.false_eq_true,if_false,h.pc,h.dest]
    erw [h.src]
    rfl
  rw [eq] at path
  refine ⟨out,path,(copy_plain prev).out w (p.output_room i),
    ⟨h.stable.copied prev,h.material.same same,h.commit prev,h.active,
     (prev.other 25#5 (by decide) (by decide) (by decide) (by decide)).trans h.counter,
     (prev.other 26#5 (by decide) (by decide) (by decide) (by decide)).trans h.position,
     same.bytes p.window.valid h.digest (by omega)⟩,?_⟩
  rw [prev.finish,h.pc,addr,BitVec.add_assoc];rfl

theorem Hashed.publish (h : Hashed p s i) (loaded : c.Ready s) :
    ∃ t, c.Local s (p.publishLog i) t ∧ Frame p s t ∧ Written p t i ∧ t.pc = p.nextPC i := by
  obtain ⟨clip,f,ready⟩ := h.clip loaded
  obtain ⟨mid,copy,g,w,pc⟩ := ready.copy (loaded.keep clip)
  have branch := continue_pc mid p.n i p.length w.stable.len w.position
  have next : (tested mid).pc = p.nextPC i := by
    rw [branch,pc,Plan.nextPC,addr,BitVec.add_assoc]
    split <;> rfl
  have obs : observations [done] mid = [[.fetch (addr c.base 500) 4]] := by rw [← pc];rfl
  have finish := fragment (output_exact c.image).2.2.2 pc
    ((loaded.keep clip).keep copy) (done_step mid) obs
      (by intro e hit;change e ∈ ([] : List Access) at hit;contradiction)
  have plain : Plain mid (tested mid) := ⟨rfl,rfl⟩
  have x := w.stable
  have st : Stable p (tested mid) := ⟨x.stack,x.len,x.work,x.output,x.data,x.rights⟩
  exact ⟨_,(clip.append copy).append finish,(f.trans g).trans (plain.unchanged rfl),
    ⟨st,w.material,w.output,w.active,w.counter,w.position,w.digest⟩,next⟩

#print axioms Plan.output_room
#print axioms OutputReady.commit
#print axioms OutputReady.copy
#print axioms Hashed.publish

end Crypto.BlsXmd.RISCV64
