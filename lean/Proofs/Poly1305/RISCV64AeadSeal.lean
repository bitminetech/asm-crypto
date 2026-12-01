import Proofs.Poly1305.RISCV64AeadOutput

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline Crypto.Reference
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.ChaCha20 (atByte readBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell address_delta bv_add_sub_add_left)
open Crypto.HMACSHA256 (copy_offset_distance)
open EthLib.Base (packBytes)

structure SealFinishTrace {base} (call : AeadInvocation base .seal) (events : List (List Access)) : Prop where
  parts : ∃ start header, events = start ++
      tagLoopObservations (sealTagObservations (routineAddress base .seal + 0xac#64)
        (aeadTagAddress call.cpu) (tagPayload call)) 0 16 ++ header ∧
    FragmentTrace sealTagStart (routineAddress base .seal + 0xa6#64) [] start ∧
    FragmentTrace sealHeader (routineAddress base .seal + 0xc4#64) [(21#5, (aeadOutput call.cpu call.capacity).base)] header

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem aead_finish_seal {base s first ciphertext} (call : AeadInvocation base .seal)
    (prior : AeadReplay .seal base call.cpu first s) (ready : TagReady call ciphertext s)
    (ok : aeadGate .seal call.text.bytes.size call.capacity = none) :
    ∃ out events, AeadReplay .seal base call.cpu (first ++ events) out ∧ AeadExitReady call out ∧ SealFinishTrace call events := by
  let staged := execute sealTagStart s
  let n := cipherCount call
  let p := (aeadOutput call.cpu call.capacity).base
  let tail := tagPayload call
  let packet := ciphertext ++ packBytes (expectedTag call ciphertext)
  have capacity : 40 + n ≤ call.capacity := accepted_has_room call ok
  have limit : 40 + n < 2 ^ 64 := capacity.trans_lt call.capacityFits
  have length : packet.size = n + 16 := by
    change (ciphertext ++ packBytes (expectedTag call ciphertext)).size = n + 16
    rw [ByteArray.size_append, ready.inputs.length]
    exact congrArg (n + ·) (Vector.size_toArray (expectedTag call ciphertext))
  have as_n : packet.size = outputBytes call := length
  have tailAddress : tail = p + 24#64 + BitVec.ofNat 64 n := rfl
  have within (i : Nat) (hi : i < 16) : (aeadOutput call.cpu call.capacity).Contains (atByte tail i) := by
    rw [atByte, tailAddress, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.outputExtent _ (by change 24 + (n + i) < call.capacity; omega)
  have checked : checkFragment encryptInstructions 0xa6 sealTagStart = true := by decide +kernel
  have noData : DataGrants sealTagStart s := by repeat' first | exact True.intro | exact rfl | constructor
  obtain ⟨start, ran, stagedReplay⟩ := prior.fragment call checked ready.pc noData
  obtain ⟨whereTo, mem, dst, zero⟩ := seal_tag_start_effect s
  change staged.pc = _ at whereTo
  change staged.mem = s.mem at mem
  change staged.reg 6#5 = _ at dst
  change staged.reg 7#5 = _ at zero
  have stack : staged.reg 2#5 = aeadWorkspace call.cpu :=
    (execute_keeps_register _ _ _ (by decide)).trans ready.inputs.arguments.stack
  have pointer : staged.reg 6#5 = tail := by rw [dst, ready.inputs.pointer, ready.inputs.count]; rfl
  have atLoop : staged.pc = routineAddress base .seal + 0xac#64 := by
    rw [whereTo, ready.pc, BitVec.add_assoc]
    rfl
  have readable (i : Nat) (hi : i < 16) : staged.mem.canRead (atByte (staged.reg 2#5 + 144#64) i) 1 = true := by
    rw [stack, ← aeadTagAddress]
    exact tag_region_read call ran i 1 (by omega)
  have writable (i : Nat) (hi : i < 16) : staged.mem.canWrite (atByte (staged.reg 6#5) i) 1 = true := by
    rw [pointer, tailAddress, atByte, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact aead_output_write call ran (24 + (n + i)) 1 (by omega)
  have apart (i : Nat) (hi : i < 16) (j : Nat) (hj : j < 16) :
      atByte (staged.reg 2#5 + 144#64) i ≠ atByte (staged.reg 6#5) j := by
    rw [stack, ← aeadTagAddress, tag_address_offset, pointer, atByte, BitVec.add_assoc, ← BitVec.ofNat_add]
    intro collision
    have localByte := caller_region_contains_offset (aeadStack call.cpu) call.stackExtent (416 + i)
      (by change 416 + i < 544; omega)
    exact call.stackOutput _ ⟨localByte, collision.symm ▸ within j hj⟩
  obtain ⟨u, copied, tagged, _, header, _, _, tag, frame, regs, tagTrace⟩ :=
    aead_copy_tag call ran (n := 0) (by decide) atLoop zero readable writable apart
  have keeps (r : Reg) (member : r ∈ heldRegisters) : u.reg r = s.reg r := by
    have static : heldRegisters.all (fun r => sealTagStart.all (fun op => !(op.target == some r))) = true := by decide
    exact (regs r member).trans (execute_keeps_register _ _ _ (List.all_eq_true.mp static _ member))
  have args : GateArguments call u :=
    ready.inputs.arguments.preserved (fun r member => keeps r (by
      simp only [argumentRegisters, heldRegisters, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      tauto))
  have count := (keeps 22#5 (by decide)).trans ready.inputs.count
  have showsTag : readBytes u.mem tail 16 = expectedTag call ciphertext := by
    rw [← ready.tag]
    apply Vector.ext
    intro i hi
    simp only [readBytes, Vector.getElem_ofFn]
    have eq := tag i (by omega) hi
    rw [pointer, stack, mem] at eq
    exact congrArg UInt8.ofBitVec eq
  have keep_cipher : messageAt u.mem (targetAddr call) n = ciphertext := by
    rw [← ready.inputs.contents]
    apply messageAt_congr
    intro i hi
    apply read8_of_cell
    rw [← mem]
    apply frame
    intro j _ hj collision
    rw [pointer, tailAddress, atByte, targetAddr] at collision
    have words := congrArg (fun q => (q - (p + 24#64)).toNat) collision
    change (p + 24#64 + BitVec.ofNat 64 i - (p + 24#64)).toNat =
      (p + 24#64 + BitVec.ofNat 64 n + BitVec.ofNat 64 j - (p + 24#64)).toNat at words
    rw [BitVec.add_assoc (p + 24#64), address_delta, address_delta, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat] at words
    omega
  have payload : messageAt u.mem (targetAddr call) packet.size = packet := by
    have tailMessage : messageAt u.mem tail 16 = packBytes (expectedTag call ciphertext) :=
      congrArg (fun v : Vector UInt8 16 => (⟨v.toArray⟩ : ByteArray)) showsTag
    have left := messageAt_extract u.mem (targetAddr call) packet.size 0 n
    have right := messageAt_extract u.mem (targetAddr call) packet.size n packet.size
    rw [Nat.min_eq_left (by omega : n ≤ packet.size), Nat.sub_zero, BitVec.add_zero, keep_cipher] at left
    have delta : packet.size - n = 16 := by omega
    rw [Nat.min_self, delta, show targetAddr call + BitVec.ofNat 64 n = tail from rfl, tailMessage] at right
    have joined := ByteArray.extract_eq_extract_append_extract (a := messageAt u.mem (targetAddr call) packet.size)
      (i := 0) (k := packet.size) n (by omega) (by omega)
    rw [show (messageAt u.mem (targetAddr call) packet.size).extract 0 packet.size =
      messageAt u.mem (targetAddr call) packet.size by simpa only [messageAt_size] using
        (ByteArray.extract_zero_size (b := messageAt u.mem (targetAddr call) packet.size)),
      left, right] at joined
    exact joined
  have cap : u.mem.read64 p = BitVec.ofNat 64 call.capacity := by
    apply initial_capacity_word call
    intro i hi
    let a := p + BitVec.ofNat 64 i
    have away : n ≤ (a - targetAddr call).toNat := by
      rw [show a = p + BitVec.ofNat 64 i from rfl, targetAddr, show (aeadOutput call.cpu call.capacity).base = p from rfl,
        bv_add_sub_add_left]
      change n ≤ (2 ^ 64 - 24 + i % 2 ^ 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      omega
    have disjoint : ∀ j, 0 ≤ j → j < 16 → a ≠ atByte (staged.reg 6#5) j := by
      intro j _ hj eq
      rw [pointer, tailAddress, atByte, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at eq
      have index := congrArg (fun q => (q - p).toNat) eq
      change (p + BitVec.ofNat 64 i - p).toNat = (p + BitVec.ofNat 64 (24 + (n + j)) - p).toNat at index
      rw [address_delta, address_delta, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at index
      omega
    exact (frame a disjoint).trans ((congrArg (fun m : Arm64.Memory => m.cells a) mem).trans
      (ready.frame a ((by decide : 432 ≤ 544).trans (output_cap_off_stack call (by have := call.capacityHeader; omega))) (fun _ => away)))
  have before (a : Word) (outside : 432 ≤ (a - (aeadStack call.cpu).base).toNat)
      (away : outputBytes call ≤ (a - targetAddr call).toNat) : u.mem.cells a = (savedFrame call.cpu).cells a := by
    have gone : ∀ i, 0 ≤ i → i < 16 → a ≠ atByte (staged.reg 6#5) i := by
      intro i _ hi eq
      rw [pointer, atByte, show tail = targetAddr call + BitVec.ofNat 64 n from rfl, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
      rw [eq, address_delta, BitVec.toNat_ofNat] at away
      change n + 16 ≤ _ at away
      omega
    exact (frame a gone).trans ((congrArg (fun m : Arm64.Memory => m.cells a) mem).trans
      (ready.frame a outside (fun _ => by change n + 16 ≤ _ at away; omega)))
  have limits := AeadMode.valid_lengths .seal call.aad.bytes call.text.bytes call.aad_count_fits call.counter
  have room : chachaSealRequired call.text.bytes ≤ call.capacity := by
    change 24 + n + 16 ≤ call.capacity
    omega
  have ref : aeadReference call = .ok ⟨call.capacity, 24, packet⟩ :=
    seal_from_calls call.key call.nonce call.text call.aad call.capacity room limits
      ciphertext (ready.encrypted rfl) _ rfl
  obtain ⟨out, finish, done, result, headerTrace⟩ :=
    aead_finish_output call tagged args header count capacity packet as_n payload ref cap before
  refine ⟨out, start ++ copied ++ finish, by simpa only [List.append_assoc] using done, result,
    ⟨start, finish, ?_, FragmentTrace.of_replay stagedReplay ready.pc (by simp), headerTrace⟩⟩
  rw [tagTrace, atLoop, stack, pointer]
  rfl

end Crypto.Poly1305.RISCV64
