import Proofs.AES128GCMAE.X86InitialCode
import Proofs.AES128GCMAE.X86ExpansionGeometry

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses)
open Crypto.Poly1305.X86_64 (execute_append storeImmediate store_immediate_effect move move_effect leaWord)
open Crypto.X86_64 (Event dataAccesses operandAccess)
open Crypto.AES128CTR.X86_64 (observations observations_append ctrAccesses)

def zeroAccesses (stack : Val) (indices : List Nat) : List (List DataAccess) :=
  indices.map fun i => [⟨true, stack + BitVec.ofNat 64 (704 + 8 * i), 8⟩]

def zeroTrace (pc stack : Val) (indices : List Nat) : List Event :=
  staticEvents pc (indices.map fun i => storeImmediate .rsp (BitVec.ofNat 64 (704 + 8 * i)) 0#64 12)
    (zeroAccesses stack indices)

private theorem zero_trace (s : Cpu) (indices : List Nat) (live : s.ms = none) :
    observations (indices.map fun i => storeImmediate .rsp (BitVec.ofNat 64 (704 + 8 * i)) 0#64 12) s =
      zeroTrace s.rip (s.regs.get .rsp) indices := by
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih =>
    let addr := BitVec.ofNat 64 (704 + 8 * i)
    rw [List.map_cons, observations, store_immediate_effect _ _ _ _ _ live, ih _ (by exact live)]
    simp [zeroTrace, zeroAccesses, staticEvents, rangeAddresses, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      dataAccesses, operandAccess, storeImmediate, fromReg, Ea.addr, Ea.offset, addr, BitVec.add_comm]

private theorem nonce_access (s : Cpu) (width : Size) (dst : GPR) (off : Val) (len : Nat) :
    ctrAccesses s (loadNonceWord width dst off len) = some [⟨false, s.regs.get .rbp + off, width.bytes⟩] := by
  change some [(⟨false, (fromReg .rbp off).addr s (s.rip + BitVec.ofNat 64 len), width.bytes⟩ : DataAccess)] = _
  simp [Ea.addr, Ea.offset, fromReg, BitVec.add_comm]

private theorem local_store_access (s : Cpu) (width : Size) (src : GPR) (off : Val) (len : Nat) :
    ctrAccesses s (storeLocal width src off len) = some [⟨true, s.regs.get .rsp + off, width.bytes⟩] := by
  change some [(⟨true, (fromReg .rsp off).addr s (s.rip + BitVec.ofNat 64 len), width.bytes⟩ : DataAccess)] = _
  simp [Ea.addr, Ea.offset, fromReg, BitVec.add_comm]

private theorem local_imm_access (s : Cpu) (width : Size) (off value : Val) (len : Nat) :
    ctrAccesses s (storeLocalImmediate width off value len) = some [⟨true, s.regs.get .rsp + off, width.bytes⟩] := by
  change some [(⟨true, (fromReg .rsp off).addr s (s.rip + BitVec.ofNat 64 len), width.bytes⟩ : DataAccess)] = _
  simp [Ea.addr, Ea.offset, fromReg, BitVec.add_comm]

def nonceAccesses (stack nonce : Val) : List (List DataAccess) :=
  [[⟨false, nonce, 8⟩], [⟨false, nonce + 8#64, 4⟩],
    [⟨true, stack + 720#64, 8⟩], [⟨true, stack + 728#64, 4⟩], [⟨true, stack + 732#64, 4⟩],
    [⟨true, stack + 800#64, 8⟩], [⟨true, stack + 808#64, 4⟩], [⟨true, stack + 812#64, 4⟩]]

def nonceTrace (pc stack nonce : Val) : List Event := staticEvents pc nonceCode (nonceAccesses stack nonce)

set_option maxRecDepth 9500 in
set_option maxHeartbeats 3000000 in
private theorem nonce_trace (s : Cpu) (live : s.ms = none) :
    observations nonceCode s = nonceTrace s.rip (s.regs.get .rsp) (s.regs.get .rbp) := by
  simp only [nonceTrace, nonceAccesses, nonceCode, observations, nonce_access, local_store_access, local_imm_access, Option.getD_some]
  simp (config := {decide := true}) only [load_nonce, store_local, store_local_imm, live, staticEvents, rangeAddresses,
    List.zip_cons_cons, List.zip_nil_left, Regs.get_set_ne, Size.bytes, BitVec.add_zero, BitVec.add_assoc] <;> rfl

def initialArgsAccesses (stack : Val) : List (List DataAccess) :=
  [[⟨true, stack + 768#64, 8⟩], [⟨true, stack + 776#64, 8⟩], [], []]

def initialArgsTrace (pc stack : Val) : List Event := staticEvents pc firstEncryptionArgs (initialArgsAccesses stack)

set_option maxRecDepth 9500 in
private theorem initial_args_trace (s : Cpu) (live : s.ms = none) :
    observations firstEncryptionArgs s = initialArgsTrace s.rip (s.regs.get .rsp) := by
  have store (u : Cpu) (off : Val) : ctrAccesses u (storeImmediate .rsp off 0#64 12) =
      some [⟨true, u.regs.get .rsp + off, 8⟩] := local_imm_access u .q off 0#64 12
  have mov (u : Cpu) : ctrAccesses u (move .rdi .rsp) = some [] := rfl
  have lea (u : Cpu) : ctrAccesses u (leaWord .rsi .rsp 704#64 8) = some [] := rfl
  simp (config := {decide := true}) only [firstEncryptionArgs, observations, initialArgsTrace, initialArgsAccesses, store, mov, lea, Option.getD_some,
    store_immediate_effect, move_effect, live, staticEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left, BitVec.add_assoc] <;> rfl

def initialEvents (pc stack nonce : Val) : List Event :=
  (zeroTrace pc stack (List.range 8) ++ nonceTrace (pc + 96#64) stack nonce) ++ initialArgsTrace (pc + 155#64) stack

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3300000 in
theorem initial_trace (s : Cpu) (live : s.ms = none) :
    observations initialBlocks s = initialEvents s.rip (s.regs.get .rsp) (s.regs.get .rbp) := by
  let cleared := execute clearBlockWords s
  have first := cleared_blocks_effect s live
  have ready : cleared.ms = none := (congrArg Cpu.ms first).trans live
  have next := nonce_effect cleared ready
  have more : (execute nonceCode cleared).ms = none := (congrArg Cpu.ms next).trans ready
  rw [initial_blocks_code, observations_append, observations_append, execute_append,
    show observations clearBlockWords s = _ from zero_trace s (List.range 8) live,
    show observations nonceCode (execute clearBlockWords s) = _ from nonce_trace cleared ready,
    show observations firstEncryptionArgs (execute nonceCode cleared) = _ from initial_args_trace _ more]
  have finalShape : (execute nonceCode cleared).rip = s.rip + 155#64 ∧
      (execute nonceCode cleared).regs.get .rsp = s.regs.get .rsp := by
    rw [next, show cleared = _ from first]
    simp (config := {decide := true}) only [Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd, and_self]
  rw [finalShape.1, finalShape.2]
  rw [show cleared = _ from first]
  rfl

private theorem zip_right {α β : Type} {as : List α} {bs : List β} {pair : α × β} (member : pair ∈ as.zip bs) :
    pair.2 ∈ bs := by
  induction as generalizing bs with
  | nil => cases member
  | cons a more ih =>
    cases bs with
    | nil => cases member
    | cons b rest =>
      rcases List.mem_cons.mp member with equal | later
      · rw [equal]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih later)

private theorem static_access {pc : Val} {ops : List Instr} {data : List (List DataAccess)} {e : Event}
    (member : e ∈ staticEvents pc ops data) : e.2.2 ∈ data :=
  zip_right (zip_right member)

theorem initial_accesses {pc stack nonce : Val} {event : Event} {a : DataAccess}
    (found : event ∈ initialEvents pc stack nonce) (member : a ∈ event.2.2) :
    (∃ i < 8, a = ⟨true, stack + BitVec.ofNat 64 (704 + 8 * i), 8⟩) ∨
      (∃ group ∈ nonceAccesses stack nonce, a ∈ group) ∨ ∃ group ∈ initialArgsAccesses stack, a ∈ group := by
  unfold initialEvents at found
  rcases List.mem_append.mp found with early | last
  · rcases List.mem_append.mp early with clear | load
    · have values : event.2.2 ∈ zeroAccesses stack (List.range 8) := static_access clear
      obtain ⟨i, valid, equal⟩ := List.mem_map.mp values
      exact .inl ⟨i, List.mem_range.mp valid, List.mem_singleton.mp (equal ▸ member)⟩
    · exact .inr (.inl ⟨event.2.2, static_access load, member⟩)
  · exact .inr (.inr ⟨event.2.2, static_access last, member⟩)

end Crypto.AES128GCMAE.X86_64
