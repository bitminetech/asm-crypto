import Proofs.SHA512Final.X86Clear
import Proofs.SHA512Blocks.X86OrdinaryLastDispatch

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512OneShot.X86_64 (lengthRead_effect length_keepsReg)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (observedDataGrants fragmentDataGrants_fromObservations
  fragmentPlacement_fromText fragment_keepsOtherText)

open Crypto.SHA512Blocks.X86_64.Caller
open Crypto.SHA512Blocks.X86_64 (returned addresses frame)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_outside_delta)

structure LengthReadWrite (base : Val) (auth : Authority) (start : Cpu) : Prop where
  text : loaded final base start
  code : CodeAuthority final base auth
  pc : start.rip = base + 115#64
  live : start.ms = none
  read : ∀ j < 8, canonical (start.regs.get .rbx + 64#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (start.regs.get .rbx + 64#64 + BitVec.ofNat 64 j)
  write : ∀ j, 112 ≤ j → j < 128 → canonical (start.regs.get .r12 + BitVec.ofNat 64 j) = true ∧
    auth.writable (start.regs.get .r12 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
private theorem lengthPlacement {base auth start count} (entry : LengthReadWrite base auth start)
    (stored : start.mem.readSize .q (start.regs.get .rbx + 64#64) = count) :
    RepairedFinalAccess base auth start finalLengthCode := by
  have data : observedDataGrants auth finalLengthCode start := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [finalLengthCode, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro event present a access p byte
      have listed : a ∈ (blockObservation finalLengthCode start).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, access⟩
      rw [length_observed start entry.live] at listed
      change a ∈ [⟨false, start.regs.get .rbx + 64#64, 8⟩,
        ⟨true, start.regs.get .r12 + 112#64, 8⟩, ⟨true, start.regs.get .r12 + 120#64, 8⟩] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain ⟨j, fit, addr⟩ := byte
      subst p
      rcases listed with rfl | rfl | rfl
      · exact entry.read j fit
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.write (112 + j) (by omega) (by change j < 8 at fit; omega)
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.write (120 + j) (by omega) (by change j < 8 at fit; omega)
  have before := lengthRead_effect start entry.live count stored
  have after := finalLengthStore_effect (finalLengthReady start) before.live
  have split : run finalLengthCode start = finalLengthDone start := by
    unfold finalLengthDone finalLengthReady run
    rw [← List.foldl_append]
    rfl
  exact fragmentPlacement_fromText (off := 115) (by decide +kernel) entry.pc entry.text entry.code data
    (by rw [split]; exact after.live)

def lengthReady (s : Cpu) (input : Input) :=
  if input.count.toNat % 128 < 112 then selected s input else clearAfterExtra s input

private theorem count_address_gaps {base a s input core} (entry : BorrowEntry base a s input)
    (site : BlocksSite base s core) (geo : Crypto.SHA512Blocks.EntryMemory
      (Crypto.SHA512Blocks.X86_64.addresses core) 1#64 (frame core)
      (Crypto.SHA512Blocks.X86_64.code core) (Crypto.SHA512Blocks.X86_64.constants core)
      (Crypto.SHA512Blocks.X86_64.link core))
    (j : Nat) (fit : j < 8) :
    let p := s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j
    8 ≤ (p - (s.regs.get .rsp - 56#64)).toNat ∧
    8 ≤ (p - (s.regs.get .rsp - 64#64)).toNat ∧
    696 ≤ (p - Crypto.Poly1305.X86_64.callerStack core 648#64).toNat ∧
    64 ≤ (p - Crypto.SHA512Block.X86_64.hashAddress core).toNat := by
  let p := (s.regs.get .rdi + 64#64) + BitVec.ofNat 64 j
  have ctx : (context s).Contains p := by
    change (context s).Contains (s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ entry.contextValid _ (by change 64 + j < 200; omega)
  have offStack : ¬(stack s).Contains p := fun stk => entry.stateStack p ⟨ctx, stk⟩
  have countGap : 8 ≤ (p - (s.regs.get .rsp - 56#64)).toNat := by
    have shift (sp : Val) : sp - 56#64 = sp - 760#64 + 704#64 := by bv_omega
    let slot := regionSlice (stack s) 704 8
    have valid := regionSlice_valid (stack s) 704 8 entry.stackValid (by change 704 + 8 ≤ 760; decide)
    have outside : ¬slot.Contains p := fun h =>
      offStack (regionSlice_inside _ 704 8 entry.stackValid (by change 704 + 8 ≤ 760; decide) p h)
    rw [shift]
    exact caller_outside_delta slot valid p outside
  have returnGap : 8 ≤ (p - (s.regs.get .rsp - 64#64)).toNat := by
    have shift (sp : Val) : sp - 64#64 = sp - 760#64 + 696#64 := by bv_omega
    let slot := regionSlice (stack s) 696 8
    have valid := regionSlice_valid (stack s) 696 8 entry.stackValid (by change 696 + 8 ≤ 760; decide)
    have outside : ¬slot.Contains p := fun h =>
      offStack (regionSlice_inside _ 696 8 entry.stackValid (by change 696 + 8 ≤ 760; decide) p h)
    rw [shift]
    exact caller_outside_delta slot valid p outside
  have frameGap : 696 ≤ (p - Crypto.Poly1305.X86_64.callerStack core 648#64).toNat := by
    have outside : ¬(frame core).Contains p := fun h =>
      offStack (regionSlice_inside _ 0 696 entry.stackValid (by change 0 + 696 ≤ 760; decide) p
        (blocksFrameAt s core site ▸ h))
    exact caller_outside_delta (frame core) geo.frameValid p outside
  have atHash : Crypto.SHA512Block.X86_64.hashAddress core = s.regs.get .rdi := site.state
  have hashGap : 64 ≤ (p - Crypto.SHA512Block.X86_64.hashAddress core).toNat := by
    rw [atHash]
    have cancel (u v : Val) : u + 64#64 + v - u = 64#64 + v := by bv_omega
    change 64 ≤ (s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j - s.regs.get .rdi).toNat
    rw [cancel]
    exact (show ∀ i : Fin 8, 64 ≤ (64#64 + BitVec.ofNat 64 i.val).toNat by decide +kernel) ⟨j, fit⟩
  exact ⟨countGap, returnGap, frameGap, hashGap⟩

private theorem clear_count_word (out start back : Mem) (buffer ptr : Val)
    (write : out = Crypto.SHA512OneShot.X86_64.clearMemory start buffer 14)
    (reset : start = back) (gap : ∀ j < 8, 112 ≤ (ptr + BitVec.ofNat 64 j - buffer).toNat) :
    out.readSize .q ptr = back.readSize .q ptr := by
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let p := ptr + BitVec.ofNat 64 j
  exact (congrArg (fun m : Mem => m.read p) write).trans
    ((clearKeepsByte _ _ p (gap j fit) 14 (by decide)).trans (congrArg (fun m : Mem => m.read p) reset))

private theorem count_from_back {base : Val} {a : Authority} {s back : Cpu} {input : Input}
    (entry : BorrowEntry base a s input) (returnShape : ExtraReturn base s back) :
    (Crypto.SHA512OneShot.X86_64.clearPrefix (run [Crypto.SHA512OneShot.X86_64.clearIndex] back) 14).mem.readSize .q
      (s.regs.get .rdi + 64#64) = back.mem.readSize .q (s.regs.get .rdi + 64#64) := by
  let start := run [Crypto.SHA512OneShot.X86_64.clearIndex] back
  have reset := resetIndex back returnShape.live
  have data : start.regs.get .r12 = s.regs.get .rdi + 72#64 :=
    ((congrArg (·.get .r12) reset.1).trans (Regs.get_set_ne _ .rcx .r12 _ (by decide))).trans returnShape.buffer
  have index : start.regs.get .rcx = 0#64 := (congrArg (·.get .rcx) reset.1).trans (Regs.get_set_same _ _ _)
  have pc : start.rip = base + 97#64 := by rw [reset.2.1, returnShape.pc, BitVec.add_assoc]; rfl
  have canonicalPC : canonical start.rip = true := by rw [pc]; exact (entry.code.code 97 (by decide +kernel)).1
  have effect := Crypto.SHA512OneShot.X86_64.clearPrefix_effect start index reset.2.2.1 canonicalPC 14 (by decide)
  refine clear_count_word _ start.mem back.mem (start.regs.get .r12) _ effect.memory reset.2.2.2 ?_
  intro j fit
  rw [data]
  have cancel (u v : Val) : u + 64#64 + v - (u + 72#64) = v - 8#64 := by bv_omega
  rw [cancel]
  exact (show ∀ i : Fin 8, 112 ≤ (BitVec.ofNat 64 i.val - 8#64).toNat by decide +kernel) ⟨j, fit⟩

private theorem count_dispatch_back {base : Val} {a : Authority} {s stage : Cpu} {input : Input}
    (entry : BorrowEntry base a s input) (placed : FinalDigestDispatch base a s stage true)
    (sub : Crypto.SHA512Blocks.X86_64.Subcall (digestCore true stage) 1#64)
    (live : stage.ms = none) (sp : stage.regs.get .rsp = s.regs.get .rsp - 56#64) :
    (returned 1 (digestCore true stage)).mem.readSize .q (s.regs.get .rdi + 64#64) =
      stage.mem.readSize .q (s.regs.get .rdi + 64#64) := by
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let p := s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j
  have gaps := count_address_gaps entry placed.geometry sub.entry.geometry j fit
  exact (sub.result.outside p gaps.2.2.1 gaps.2.2.2).trans (digest_keeps_other placed live sp p gaps.1 gaps.2.1)

private theorem count_after_chain (after middle before : Mem) (p v : Val)
    (clear : after.readSize .q p = middle.readSize .q p)
    (blocks : middle.readSize .q p = before.readSize .q p)
    (initial : before.readSize .q p = v) : after.readSize .q p = v :=
  clear.trans (blocks.trans initial)

private theorem countAfterClear {base a s input} (entry : BorrowEntry base a s input)
    (long : 112 ≤ input.count.toNat % 128) :
    (clearAfterExtra s input).mem.readSize .q (s.regs.get .rdi + 64#64) = input.count :=
  count_after_chain (clearAfterExtra s input).mem
    (returned 1 (digestCore true (selected s input))).mem (selected s input).mem
    (s.regs.get .rdi + 64#64) input.count
    (@count_from_back base a s (returned 1 (digestCore true (selected s input))) input entry
      (extra_return entry long))
    (@count_dispatch_back base a s (selected s input) input entry
      (extra_block entry long).placed (extra_block entry long).borrow
      (selection entry.toEntry).live (selection entry.toEntry).stack)
    (selection entry.toEntry).count

structure Ready (base : Val) (a : Authority) (s : Cpu) (input : Input) : Prop where
  pc : (lengthReady s input).rip = base + 115#64
  live : (lengthReady s input).ms = none
  stack : (lengthReady s input).regs.get .rsp = s.regs.get .rsp - 56#64
  state : (lengthReady s input).regs.get .rbx = s.regs.get .rdi
  buffer : (lengthReady s input).regs.get .r12 = s.regs.get .rdi + 72#64
  output : (lengthReady s input).regs.get .rbp = s.regs.get .rsi
  count : (lengthReady s input).mem.readSize .q (s.regs.get .rdi + 64#64) = input.count
  text : loaded final base (lengthReady s input)
  image : ∀ p, (blockImage base).Contains p → (lengthReady s input).mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
theorem length_ready {base a s input} (entry : BorrowEntry base a s input) : Ready base a s input := by
  by_cases short : input.count.toNat % 128 < 112
  · have choose := selection entry.toEntry
    have same : lengthReady s input = selected s input := if_pos short
    exact ⟨(congrArg Cpu.rip same).trans (choose.cursor.trans (congrArg (base + ·) (if_pos short))),
      (congrArg Cpu.ms same).trans choose.live, (congrArg (fun u : Cpu => u.regs.get .rsp) same).trans choose.stack,
      (congrArg (fun u : Cpu => u.regs.get .rbx) same).trans choose.context,
      (congrArg (fun u : Cpu => u.regs.get .r12) same).trans choose.buffer,
      (congrArg (fun u : Cpu => u.regs.get .rbp) same).trans choose.output,
      (congrArg (fun u : Cpu => u.mem.readSize .q (s.regs.get .rdi + 64#64)) same).trans choose.count,
      same.symm ▸ choose.text, fun p within =>
        (congrArg (fun u : Cpu => u.mem.read p) same).trans (pathKeepsByte choose.path p (entry.imageImmutable p within))⟩
  · have long := Nat.le_of_not_gt short
    have clear := clear_extra entry long
    have same : lengthReady s input = clearAfterExtra s input := if_neg short
    exact ⟨(congrArg Cpu.rip same).trans clear.pc, (congrArg Cpu.ms same).trans clear.live,
      (congrArg (fun u : Cpu => u.regs.get .rsp) same).trans clear.stack,
      (congrArg (fun u : Cpu => u.regs.get .rbx) same).trans clear.state,
      (congrArg (fun u : Cpu => u.regs.get .r12) same).trans clear.buffer,
      (congrArg (fun u : Cpu => u.regs.get .rbp) same).trans clear.digest,
      (congrArg (fun u : Cpu => u.mem.readSize .q (s.regs.get .rdi + 64#64)) same).trans (countAfterClear entry long),
      same.symm ▸ clear.text, fun p within => (congrArg (fun u : Cpu => u.mem.read p) same).trans (clear.image p within)⟩


def lastEntry (s : Cpu) (input : Input) := digestCore false (lengthWords (lengthReady s input))

structure Last (base : Val) (authority : Authority) (s : Cpu) (input : Input) : Prop where
  encoding : RepairedFinalAccess base authority (lengthReady s input) finalLengthCode
  placed : FinalDigestDispatch base authority s (lengthWords (lengthReady s input)) false
  borrow : Crypto.SHA512Blocks.X86_64.Subcall (lastEntry s input) 1#64
  digestArg : (lengthWords (lengthReady s input)).regs.get .rbp = s.regs.get .rsi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem last_dispatch {base authority s input} (entry : BorrowEntry base authority s input) :
    Last base authority s input := by
  let ready := lengthReady s input
  let after := lengthWords ready
  have args := length_ready entry
  have rules := entry.code
  have read (j : Nat) (fit : j < 8) : canonical (ready.regs.get .rbx + 64#64 + BitVec.ofNat 64 j) = true ∧
      authority.readable (ready.regs.get .rbx + 64#64 + BitVec.ofNat 64 j) := by
    rw [show ready.regs.get .rbx = _ from args.state, BitVec.add_assoc,
      ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    exact entry.contextRead _ (caller_region_contains_offset _ entry.contextValid _
      (by change 64 + j < 200; omega))
  have write (j : Nat) (_ : 112 ≤ j) (fit : j < 128) :
      canonical (ready.regs.get .r12 + BitVec.ofNat 64 j) = true ∧ authority.writable (ready.regs.get .r12 + BitVec.ofNat 64 j) := by
    rw [show ready.regs.get .r12 = _ from args.buffer, BitVec.add_assoc,
      ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
    exact entry.contextWrite _ (caller_region_contains_offset _ entry.contextValid _
      (by change 72 + j < 200; omega))
  have count : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = input.count := by
    rw [show ready.regs.get .rbx = _ from args.state]
    exact args.count
  have code := lengthPlacement ⟨args.text, rules, args.pc, args.live, read, write⟩ count
  have loadedAfter := fragment_keepsOtherText code rules args.text
  have readEffect := lengthRead_effect ready args.live input.count count
  have store := finalLengthStore_effect (finalLengthReady ready) readEffect.live
  have afterEq : after = finalLengthDone ready := rfl
  have afterPC : after.rip = base + BitVec.ofNat 64 (digestBufferOffset false) := by
    rw [afterEq]
    change (run finalLengthStore (finalLengthReady ready)).rip = _
    rw [store.pc, readEffect.pc, show ready.rip = _ from args.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have keeps (r : GPR) (ra : r ≠ .rax) (rd : r ≠ .rdx) : after.regs.get r = ready.regs.get r :=
    (congrArg (fun u : Cpu => u.regs.get r) afterEq).trans (length_keepsReg ready args.live input.count count r ra rd)
  have final : FinalDigestInput base s after false :=
    ⟨loadedAfter, afterPC, store.live, (keeps .rsp (by decide) (by decide)).trans args.stack,
      (keeps .rbx (by decide) (by decide)).trans args.state,
      (keeps .r12 (by decide) (by decide)).trans args.buffer⟩
  have canon : canonical (base + 288#64) = true := entry.canonicalImage _
    (caller_region_contains_offset _ entry.imageValid 288 (by change 288 < 2064; decide))
  have placed := digest_dispatch entry.toGeometry canon final
  have native := borrow_compression entry placed (fun p h =>
    (pathKeepsByte (MachineSeedPath.fragment code) p (entry.imageImmutable p h)).trans (args.image p h))
  exact ⟨code, placed, native, (keeps .rbp (by decide) (by decide)).trans args.output⟩

end Crypto.SHA512Final.X86_64
