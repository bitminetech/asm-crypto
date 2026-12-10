import Proofs.BlsG1Mul.X86ADXSelectLoop
import Proofs.BlsG1Double.Representation

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)
open Crypto.BlsG1Double (pointRegion)
open Crypto.Poly1305.X86_64 (CodeAuthority)
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

def selectedWord (s : Cpu) (bit : Bool) (i : Nat) :=
  (byteView s.mem).read64 ((if bit then s.regs.get .rbp else s.regs.get .rsp + 144#64) + BitVec.ofNat 64 (i*8))

private theorem fresh_destination (s : Cpu) (n : Nat) (fit : n < 18) :
    (writeWords (byteView s.mem) (s.regs.get .rsp + 144#64) (selectedWord s false) n).read64
      (s.regs.get .rsp + 144#64 + BitVec.ofNat 64 (n*8)) =
      (byteView s.mem).read64 (s.regs.get .rsp + 144#64 + BitVec.ofNat 64 (n*8)) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

private theorem fresh_input (s : Cpu) (bit : Bool) (n : Nat) (fit : n < 18)
    (dstValid : (pointRegion (s.regs.get .rsp + 144#64)).Valid)
    (srcValid : (pointRegion (s.regs.get .rbp)).Valid)
    (apart : (pointRegion (s.regs.get .rsp + 144#64)).Disjoint (pointRegion (s.regs.get .rbp))) :
    (writeWords (byteView s.mem) (s.regs.get .rsp + 144#64) (selectedWord s bit) n).read64
      (s.regs.get .rbp + BitVec.ofNat 64 (n*8)) =
      (byteView s.mem).read64 (s.regs.get .rbp + BitVec.ofNat 64 (n*8)) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  let x := s.regs.get .rbp + BitVec.ofNat 64 (n*8) + BitVec.ofNat 64 j.val
  have inside : (pointRegion (s.regs.get .rbp)).Contains x := by
    unfold x
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ srcValid _ (by change n*8+j.val < 144; have := j.isLt; omega)
  have dist := caller_outside_delta _ dstValid x (fun hit => apart x ⟨hit,inside⟩)
  change 144 ≤ (x - (s.regs.get .rsp + 144#64)).toNat at dist
  change 8*n ≤ (x - (s.regs.get .rsp + 144#64)).toNat
  omega

theorem selector_prefix_memory {base : Val} {auth : Authority} (s : Cpu) (bit : Bool)
    (live : s.ms = none) (pc : s.rip = base + 415#64)
    (cursor : s.regs.get .r8 = 0#64) (mask : s.regs.get .rax = if bit then -1#64 else 0#64)
    (target : canonical s.rip = true)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (codeAuthority : CodeAuthority instructions base auth) (rights : SelectorRights auth s)
    (dstValid : (pointRegion (s.regs.get .rsp + 144#64)).Valid)
    (srcValid : (pointRegion (s.regs.get .rbp)).Valid)
    (apart : (pointRegion (s.regs.get .rsp + 144#64)).Disjoint (pointRegion (s.regs.get .rbp)))
    (n : Nat) (bound : n ≤ 18) :
    byteView (selectPrefix s n).mem =
      writeWords (byteView s.mem) (s.regs.get .rsp + 144#64) (selectedWord s bit) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := selectPrefix s n
    let i : Fin 18 := ⟨n,by omega⟩
    have prev := (selector_prefix s bit live pc cursor mask target code codeAuthority rights n (by omega)).2
    have here : mid.rip = s.rip := by rw [prev.pc,if_pos (by omega : n < 18),BitVec.add_zero]
    have step := select_step_effect mid i bit prev.live prev.cursor (prev.mask.trans mask) (here ▸ target)
    have dst : pointAddress mid = s.regs.get .rsp + 144#64 + BitVec.ofNat 64 (n*8) := by
      unfold pointAddress
      rw [show mid.regs.get .rsp = s.regs.get .rsp from prev.stack,
        show mid.regs.get .r8 = BitVec.ofNat 64 (n*8) from prev.cursor]
      bv_omega
    have src : inputAddress mid = s.regs.get .rbp + BitVec.ofNat 64 (n*8) := by
      unfold inputAddress
      rw [show mid.regs.get .rbp = s.regs.get .rbp from prev.input,
        show mid.regs.get .r8 = BitVec.ofNat 64 (n*8) from prev.cursor]
    have chosen : mid.mem.readSize .q (if bit then inputAddress mid else pointAddress mid) =
        selectedWord s bit n := by
      rw [byteView_read64,src,dst,ih (by omega)]
      cases bit
      · simpa [selectedWord] using fresh_destination s n (by omega)
      · simpa [selectedWord] using fresh_input s true n (by omega) dstValid srcValid apart
    change byteView (execute selectRound mid).mem = _
    rw [step.memory,chosen,dst,byteView_write64,ih (by omega)]
    simp only [writeWords,Nat.mul_comm]

theorem selector_final_words {s out : Cpu} {bit : Bool}
    (memory : byteView out.mem =
      writeWords (byteView s.mem) (s.regs.get .rsp + 144#64) (selectedWord s bit) 18) :
    ∀ i : Fin 18, (byteView out.mem).read64
      (s.regs.get .rsp + 144#64 + BitVec.ofNat 64 (i.val*8)) =
      (byteView s.mem).read64
      ((if bit then s.regs.get .rbp else s.regs.get .rsp + 144#64) + BitVec.ofNat 64 (i.val*8)) := by
  intro i
  rw [memory]
  simpa only [selectedWord,Nat.mul_comm] using
    writeWords_word (byteView s.mem) (s.regs.get .rsp + 144#64) (selectedWord s bit) 18 i.val i.isLt (by decide)

#print axioms selector_final_words

theorem selector_final_point {s out : Cpu} {bit : Bool}
    (memory : byteView out.mem =
      writeWords (byteView s.mem) (s.regs.get .rsp + 144#64) (selectedWord s bit) 18) :
    Crypto.BlsG1Double.pointValue (byteView out.mem) (s.regs.get .rsp + 144#64) =
      Crypto.BlsG1Double.pointValue (byteView s.mem)
        (if bit then s.regs.get .rbp else s.regs.get .rsp + 144#64) := by
  have words := selector_final_words memory
  have w0 := words ⟨0, by decide⟩
  have w1 := words ⟨1, by decide⟩
  have w2 := words ⟨2, by decide⟩
  have w3 := words ⟨3, by decide⟩
  have w4 := words ⟨4, by decide⟩
  have w5 := words ⟨5, by decide⟩
  have w6 := words ⟨6, by decide⟩
  have w7 := words ⟨7, by decide⟩
  have w8 := words ⟨8, by decide⟩
  have w9 := words ⟨9, by decide⟩
  have w10 := words ⟨10, by decide⟩
  have w11 := words ⟨11, by decide⟩
  have w12 := words ⟨12, by decide⟩
  have w13 := words ⟨13, by decide⟩
  have w14 := words ⟨14, by decide⟩
  have w15 := words ⟨15, by decide⟩
  have w16 := words ⟨16, by decide⟩
  have w17 := words ⟨17, by decide⟩
  cases bit <;>
    simp_all [Crypto.BlsG1Double.pointValue, Crypto.BlsFp2Mul.fieldValue,
      Crypto.BlsFpNeg.ARM64.readWords, BitVec.add_assoc]

#print axioms selector_final_point

#print axioms selector_prefix_memory
end Crypto.BlsG1Mul.Standard.X86_64.ADX
