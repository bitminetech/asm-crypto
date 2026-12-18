import Proofs.BlsXmd.RISCVFrame
import Proofs.BlsXmd.ARMFields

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

def indexState (s : CPU) :=
  let m := s.mem.write8 (s.reg 24#5+32) ((s.reg 25#5).truncate 8)
  let t := (s.put 6 (s.reg 24#5+32)).write m
  let t := ((t.put 6 (s.reg 24#5+33)).put 7 (s.reg 20#5+64)).put 28 (m.read64 (s.reg 20#5+328))
  t.advance 18

def indexEvents (s : CPU) : Events :=
  [[.fetch s.pc 4],[.fetch (s.pc+4) 4,.write (s.reg 24#5+32) .byte],
    [.fetch (s.pc+8) 2],[.fetch (s.pc+10) 4],[.fetch (s.pc+14) 4,.read (s.reg 20#5+328) .double]]

theorem index_step (s : CPU) : execute putIndex s = indexState s := by
  simp (config := {decide := true}) [execute,putIndex,indexState,suffix,ld,sb,add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc,Width.store,Width.load]
  all_goals simp [CPU.advance,CPU.put,CPU.write,BitVec.add_assoc]

theorem index_events (s : CPU) : observations putIndex s = indexEvents s := by
  simp (config := {decide := true}) [observations,putIndex,indexEvents,suffix,ld,sb,add,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem index_data (i : Nat) (size : a.size = 32)
    (data : Holds s.mem (s.reg 24#5) a)
    (index : s.reg 25#5 = BitVec.ofNat 64 (i+1)) :
    Holds (indexState s).mem (s.reg 24#5) (a ++ i2osp (i+1) 1) := by
  have mem : (indexState s).mem =
      s.mem.write8 (s.reg 24#5+32) ((s.reg 25#5).truncate 8) := rfl
  have p : s.reg 24#5+32 = addr (s.reg 24#5) a.size := by rw [size];rfl
  rw [mem,index,trunc_nat,counter_encoding,p]
  exact append_byte data (by omega) _

def Plan.front (p : Plan c) (i : Nat) := previous p.seed p.suffix i ++ i2osp (i+1) 1

theorem Plan.front_size (p : Plan c) (i : Nat) : (p.front i).size = 33 := by
  rw [Plan.front,ByteArray.size_append,previous_size p.seed_size,i2osp_size]

theorem Plan.buf_plus (p : Plan c) (j : Nat) :
    addr p.buf j = addr p.work.base (8+j) := addr_add _ _ _

theorem Plan.data_plus (p : Plan c) (j : Nat) :
    addr p.data j = addr p.work.base (368+j) := addr_add _ _ _

structure Indexed (p : Plan c) (s : CPU) (i : Nat) : Prop extends Progress p s i where
  pc : s.pc = addr c.base 398
  payload : Holds s.mem p.data (p.front i)
  dest : s.reg 6#5 = addr p.work.base 401
  source : s.reg 7#5 = addr p.work.base 72
  count : s.reg 28#5 = BitVec.ofNat 64 p.suffix.size

theorem index_frame (s : CPU) : Writes s.mem (indexState s).mem (s.reg 24#5+32) 1 :=
  Writes.byte s.mem _ ((s.reg 25#5).truncate 8)

theorem RoundStart.indexed (h : RoundStart p s i) (loaded : c.Ready s) :
    c.Local s (indexEvents s) (indexState s) ∧ Frame p s (indexState s) ∧
      Indexed p (indexState s) i := by
  have g := h.stable
  have room := p.bound
  have dst : s.reg 24#5+32#64 = addr p.work.base 400 := by
    rw [g.data,Plan.data,addr,BitVec.add_assoc];rfl
  have count : s.reg 20#5+328#64 = addr p.work.base 336 := by
    rw [g.work,Plan.buf,addr,BitVec.add_assoc];rfl
  have a := g.rights.store p.window.valid p.window.workHeld 400 1 (by omega)
  have b := g.rights.load p.window.valid (fun q hit => .inr (p.window.workHeld q hit)) 336 8 (by omega)
  rw [← dst] at a
  rw [← count] at b
  have permit : Permitted s (indexEvents s) := by
    intro e hit
    change e ∈ [Access.write (s.reg 24#5+32) .byte,.read (s.reg 20#5+328) .double] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · simpa [Access.permitted,Width.bytes,Nat.mod_one] using a
    · have align := addr_aligned _ 336 p.window.aligned (by decide)
      simp only [Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
      exact ⟨by erw [count];exact align,b⟩
  have path := fragment (first_exact c.image).2.2.2 h.pc loaded (index_step s) (index_events s) permit
  have writes := index_frame s
  have eq : s.reg 24#5+32 = addr p.work.base 400 := dst
  rw [eq] at writes
  have space : 400+1 ≤ p.work.bytes := by omega
  have material := h.material.store writes space (by decide)
  have plain : Plain s (indexState s) := by
    constructor <;> simp (config := {decide := true}) [indexState]
  have stable : Stable p (indexState s) :=
    by
      refine ⟨?_,?_,?_,?_,?_,g.rights.keep writes⟩
      all_goals simp (config := {decide := true}) [indexState,g.stack,g.len,g.work,g.output,g.data]
  have start : Holds s.mem (s.reg 24#5) (Crypto.BlsXmd.previous p.seed p.suffix i) := by
    rw [g.data];exact h.previous
  refine ⟨path,plain.work writes space,
    ⟨stable,material,h.output.store writes space,h.active,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · simp (config := {decide := true}) [indexState,h.counter]
  · simp (config := {decide := true}) [indexState,h.position]
  · change s.pc+18 = _
    rw [h.pc,addr,BitVec.add_assoc];rfl
  · have data := index_data i (previous_size p.seed_size p.suffix i) start h.counter
    rw [g.data] at data
    exact data
  · simp (config := {decide := true}) only [indexState,reg_advance,reg_put,reg_write,if_false,if_true]
    rw [g.data,Plan.data,addr,BitVec.add_assoc];rfl
  · simp (config := {decide := true}) only [indexState,reg_advance,reg_put,if_false,if_true]
    rw [g.work,Plan.buf,addr,BitVec.add_assoc];rfl
  · simp (config := {decide := true}) only [indexState,reg_advance,reg_put,if_false,if_true]
    change (indexState s).mem.read64 (s.reg 20#5+328#64) = _
    rw [count];exact material.count

theorem Indexed.copied (h : Indexed p s i) (loaded : c.Ready s) :
    let t := Crypto.BlsXmd.RISCV64.copied false s p.suffix.size
    c.Local s (copyLog false s p.suffix.size) t ∧ Frame p s t ∧ BlockReady p t i := by
  have len := p.suffix_size
  have cap := p.bound
  have room : 401+p.suffix.size ≤ p.work.bytes := by omega
  have args := h.stable.copy_suffix h.source h.dest h.count (by decide) room
  obtain ⟨path,prev⟩ := c.copy .block args h.pc loaded
  change Prefix false s (Crypto.BlsXmd.RISCV64.copied false s p.suffix.size) p.suffix.size p.suffix.size at prev
  have writes := prev.frame
  rw [h.dest] at writes
  have plain := copy_plain prev
  have stable := h.stable.copied prev
  refine ⟨path,plain.work writes room,
    ⟨stable,h.material.store writes room (by omega),h.output.store writes room,h.active,
    (prev.other 25#5 (by decide) (by decide) (by decide) (by decide)).trans h.counter,
    (prev.other 26#5 (by decide) (by decide) (by decide) (by decide)).trans h.position⟩,
    ?_,?_,?_⟩
  · rw [prev.finish,h.pc,addr,BitVec.add_assoc];rfl
  · have front := writes.away (k := 368) h.payload (by rw [p.front_size];omega)
      (by rw [p.front_size];decide) (by omega)
    have tag := prev.copy (a := p.suffix) (by
      change Holds s.mem (s.reg 7#5) _
      rw [h.source];exact h.material.suffix)
    rw [h.dest] at tag
    apply Holds.append front
    rw [p.front_size,addr_add]
    exact tag
  · rw [prev.dest,toAddr,h.dest,addr_add,p.pre_size,Plan.data,addr_add]
    rw [show 401+p.suffix.size = 368+(33+p.suffix.size) by omega]

#print axioms index_step
#print axioms index_events
#print axioms index_data
#print axioms Plan.front_size
#print axioms Plan.buf_plus
#print axioms Plan.data_plus
#print axioms index_frame
#print axioms RoundStart.indexed
#print axioms Indexed.copied

end Crypto.BlsXmd.RISCV64
