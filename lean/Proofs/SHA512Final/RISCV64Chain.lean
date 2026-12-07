import Proofs.SHA512Final.RISCV64Octets
import Proofs.SHA512Blocks.RISCV64SingleCallReference

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Reference.SHA512Final (Input digestState)
open Crypto.Reference.SHA512Block (State Block compress)
open Crypto.Reference.SHA512Blocks (readBlocks readState sha512Blocks compressBlocks)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock blockAt)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Blocks.RISCV64 (Subcall snapshot returned)
open Crypto.SHA512Blocks (state_read64)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.SHA512OneShot (blockFromBytes readBlock_fromOctets)
open Crypto.SHA512OneShot.RISCV64 (writeEncodedLength writeEncodedLength_result)
open Crypto.ChaCha20 (readBytes)

private theorem readArrayByte (m : Arm64.Memory) (p : Addr) (n j : Nat) (h : j < n) :
    (readBytes m p n).toArray[j]! = UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 j)) := by
  have size : (readBytes m p n).toArray.size = n := Vector.size_toArray _
  have fit : j < (readBytes m p n).toArray.size := (congrArg (j < ·) size).mpr h
  refine (getElem!_pos _ j fit).trans ?_
  rw [Vector.getElem_toArray]
  change (Vector.ofFn (fun i : Fin n => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val))))[j] = _
  exact Vector.getElem_ofFn h

private theorem snapshot_padded_block (m : Arm64.Memory) (p : Addr) (b : Block)
    (encoded : blockFromBytes m p = b) :
    readBlocks (readBytes m p 128).toArray 1 = [b] := by
  let bytes := readBytes m p 128
  have size : 128 ≤ bytes.toArray.size := le_of_eq (Vector.size_toArray _).symm
  have memory : blockFromBytes m p = blockAt bytes.toArray 0 := by
    apply readBlock_fromOctets _ _ _ _ size
    intro j fits
    rw [Nat.zero_add]
    exact (readArrayByte m p 128 j fits).symm
  have one (data : Array UInt8) : readBlocks data 1 = [blockAt data 0] := rfl
  exact (one bytes.toArray).trans (congrArg (fun v => [v]) (memory.symm.trans encoded))

private theorem compress_loaded {s : CPU} (sub : Subcall s 1#64) (block : Block) (chain : State)
    (bytes : blockFromBytes s.mem (s.reg 11#5) = block)
    (hash : ∀ i : Fin 8, s.mem.read64 (s.reg 10#5 + wordOffset i.val) = chain.words.get i)
    (i : Fin 8) :
    (returned s 1).mem.read64 (s.reg 10#5 + wordOffset i.val) = (compress block chain).words.get i := by
  let args := snapshot s 1#64
  have words (j : Fin 8) : (readState args.state).words.get j = chain.words.get j :=
    (state_read64 s.mem (s.reg 10#5) args.state sub.encoding.1 j).trans (hash j)
  have start : readState args.state = chain := (State.mk.injEq ..).mpr
    ⟨words 0, words 1, words 2, words 3, words 4, words 5, words 6, words 7⟩
  have blocks : readBlocks args.data.toArray (1#64).toNat = [block] :=
    snapshot_padded_block s.mem (s.reg 11#5) block bytes
  have result := (sub.reference i).2
  have ref : (sha512Blocks (readState args.state) args.data.toArray (1#64).toNat).2 = compress block chain := by
    simp only [sha512Blocks, start, blocks, compressBlocks, List.foldl_cons, List.foldl_nil]
  exact result.trans (congrArg (fun h : State => h.words.get i) ref)

def hashAddr (s : CPU) (i : Fin 8) := s.reg 10#5 + wordOffset i.val

theorem hash_cell_in_context {base s input} (entry : MarkerEntry base s input) (i j : Fin 8) :
    (context s).Contains (hashAddr s i + BitVec.ofNat 64 j.val) := by
  unfold hashAddr
  rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact in_context entry _ (by omega)

private theorem hash_gap (s : CPU) (i j : Fin 8) :
    128 ≤ (hashAddr s i + BitVec.ofNat 64 j.val - buffer s).toNat ∧
    16 ≤ (hashAddr s i + BitVec.ofNat 64 j.val - (buffer s + 112#64)).toNat := by
  have cancel (a b c : Addr) : a + b - (a + c) = b - c := by bv_omega
  simp only [hashAddr, buffer, wordOffset, BitVec.add_assoc, cancel]
  revert i j
  decide +kernel

set_option maxRecDepth 16384 in
private theorem selected_chain {base s input} (entry : PaddingEntry base s input)
    (initial : ChainLoaded s input) (i : Fin 8) :
    (chosen s input).mem.read64 (hashAddr s i) = input.chain.words.get i := by
  refine Eq.trans ?_ (initial i)
  apply read64_eq_of_cells
  intro j
  exact selected_keeps entry _ (hash_cell_in_context entry.toMarkerEntry i j) (hash_gap s i j).1

private abbrev extraChain (input : Input) := compress (firstPadBlock (paddingWitness input)) input.chain

set_option maxRecDepth 16384 in
private theorem extra_hash {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (initial : ChainLoaded s input)
    (long : 112 ≤ input.count.toNat % 128) (i : Fin 8) :
    let core := extraEntry (chosen s input)
    core.mem.read64 (core.reg 10#5 + wordOffset i.val) = input.chain.words.get i := by
  let core := extraEntry (chosen s input)
  have addr := congrArg (· + wordOffset i.val) (extra_dispatch entry.toDispatchEntry scope permissions long).site.state
  refine (congrArg core.mem.read64 addr).trans (Eq.trans ?_ (selected_chain entry.toPaddingEntry initial i))
  exact read64_eq_of_cells (hashAddr s i)
    (fun j => extra_keeps_context entry _ (hash_cell_in_context entry.toMarkerEntry i j))

set_option maxRecDepth 16384 in
private theorem extra_chain {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (initial : ChainLoaded s input)
    (tail : TailLoaded s input) (long : 112 ≤ input.count.toNat % 128) (i : Fin 8) :
    (extraReturned (chosen s input)).mem.read64 (hashAddr s i) = (extraChain input).words.get i := by
  let back := extraReturned (chosen s input)
  have addr := congrArg (· + wordOffset i.val) (extra_dispatch entry.toDispatchEntry scope permissions long).site.state
  exact (congrArg back.mem.read64 addr).symm.trans
    (compress_loaded (extra_borrow entry scope permissions long) (firstPadBlock (paddingWitness input))
      input.chain (extra_octets entry scope permissions tail long) (extra_hash entry scope permissions initial long) i)

def beforeLast (input : Input) : State :=
  if input.count.toNat % 128 < 112 then input.chain else extraChain input

set_option maxRecDepth 16384 in
private theorem ready_chain {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (initial : ChainLoaded s input)
    (tail : TailLoaded s input) (i : Fin 8) :
    (lengthReady s input).mem.read64 (hashAddr s i) = (beforeLast input).words.get i := by
  let read := fun u : CPU => u.mem.read64 (hashAddr s i)
  by_cases short : input.count.toNat % 128 < 112
  · have same : lengthReady s input = chosen s input := if_pos short
    have expected : beforeLast input = input.chain := if_pos short
    exact (congrArg read same).trans ((selected_chain entry.toPaddingEntry initial i).trans
      (congrArg (fun h : State => h.words.get i) expected).symm)
  · have long := Nat.le_of_not_gt short
    have same : lengthReady s input = extraCleared (chosen s input) := if_neg short
    have expected : beforeLast input = extraChain input := if_neg short
    have kept : read (extraCleared (chosen s input)) = read (extraReturned (chosen s input)) :=
      read64_eq_of_cells (hashAddr s i)
        (fun j => clear_keeps entry scope permissions long _ ((by decide : 112 ≤ 128).trans (hash_gap s i j).1))
    exact (congrArg read same).trans (kept.trans ((extra_chain entry scope permissions initial tail long i).trans
      (congrArg (fun h : State => h.words.get i) expected).symm))

private theorem final_hash_admission (start width core : CPU) (p widthBase target : Addr) (count : Addr)
    (given : Crypto.SHA512OneShot.RISCV64.LengthResult start width count)
    (loc : start.reg 18#5 = widthBase)
    (cells : ∀ j : Fin 8, core.mem.cells (p + BitVec.ofNat 64 j.val) = width.mem.cells (p + BitVec.ofNat 64 j.val))
    (gap : ∀ j : Fin 8, 16 ≤ (p + BitVec.ofNat 64 j.val - (widthBase + 112#64)).toNat)
    (initial : start.mem.read64 p = target) :
    core.mem.read64 p = target :=
  (@read64_eq_of_cells core.mem start.mem p (fun j =>
    (cells j).trans (given.outside _ ((congrArg
      (fun q : Addr => 16 ≤ (p + BitVec.ofNat 64 j.val - (q + 112#64)).toNat) loc).mpr (gap j))))).trans initial

private theorem hash_kept_octet {base s input} (entry : BorrowEntry base s input) (scope : BorrowScope)
    (permissions : ScopedPermissions scope s.mem) (i j : Fin 8) :
    (lastEntry (lengthReady s input)).mem.cells (hashAddr s i + BitVec.ofNat 64 j.val) =
      (writeEncodedLength (lengthReady s input)).mem.cells (hashAddr s i + BitVec.ofNat 64 j.val) :=
  last_keeps_sealed entry scope permissions (hashAddr s i + BitVec.ofNat 64 j.val)
    (hash_cell_in_context entry.toMarkerEntry i j)

private theorem hash_addr_transport (memory : Arm64.Memory) (actual target value : Addr)
    (ptr : actual = target) (native : memory.read64 target = value) :
    memory.read64 actual = value :=
  (congrArg memory.read64 ptr).trans native

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
private theorem last_hash {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (initial : ChainLoaded s input)
    (tail : TailLoaded s input) (i : Fin 8) :
    (lastEntry (lengthReady s input)).mem.read64 ((lastEntry (lengthReady s input)).reg 10#5 + wordOffset i.val) =
      (beforeLast input).words.get i :=
  hash_addr_transport (lastEntry (lengthReady s input)).mem
    ((lastEntry (lengthReady s input)).reg 10#5 + wordOffset i.val) (hashAddr s i) ((beforeLast input).words.get i)
    (congrArg (· + wordOffset i.val) (last_dispatch entry scope permissions).site.state)
    (final_hash_admission (lengthReady s input) (writeEncodedLength (lengthReady s input))
      (lastEntry (lengthReady s input)) (hashAddr s i) (buffer s) ((beforeLast input).words.get i)
      ((lengthReady s input).mem.read64 ((lengthReady s input).reg 8#5 + 64#64))
      (writeEncodedLength_result (lengthReady s input) _ rfl) (length_geometry entry scope permissions).buffer
      (hash_kept_octet entry scope permissions i) (fun j => (hash_gap s i j).2)
      (ready_chain entry scope permissions initial tail i))

set_option maxRecDepth 16384 in
theorem last_chain {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (initial : ChainLoaded s input)
    (tail : TailLoaded s input) (i : Fin 8) :
    (lastReturned (lengthReady s input)).mem.read64 (hashAddr s i) = (digestState input).words.get i := by
  let back := lastReturned (lengthReady s input)
  have addr := congrArg (· + wordOffset i.val) (last_dispatch entry scope permissions).site.state
  have expect : digestState input = compress (lastPadBlock (paddingWitness input)) (beforeLast input) :=
    digestState_witness input
  have computed := compress_loaded (last_borrow entry scope permissions) (lastPadBlock (paddingWitness input))
    (beforeLast input) (last_octets entry scope permissions tail) (last_hash entry scope permissions initial tail) i
  exact (congrArg back.mem.read64 addr).symm.trans (computed.trans (congrArg (fun h : State => h.words.get i) expect).symm)

end Crypto.SHA512Final.RISCV64
