import Proofs.Secp256k1ECDH.X86Peer
namespace Crypto.Secp256k1.ECDH.X86_64

open X86
theorem parent_trace_length (ops : List Instr) (s : Cpu) : (parentTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [parentTrace, List.length_cons, ih]



open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.Secp256k1.PointMul.X86_64 (restoreCode)
open Crypto.P256.PointLoad (read_word_on read_limbs_on)
open Crypto.HMACSHA256.X86_64 (savedOffset restoredState restored_stack_and_link restored_register
  restored_status restored_live frame_saved_word frame_saved_memory)

set_option maxRecDepth 19000
set_option maxHeartbeats 1500000

open Crypto.P256.PointLoad.X86_64 (view_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)

attribute [local irreducible] LiftX.lift initialKey

structure PeerRejected (s t : Cpu) : Prop where
  status : t.regs.get .rax = 5#64
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  outside : ∀ q, ¬(frame s).Contains q → t.mem.read q = s.mem.read q
  live : t.ms = none


theorem peer_rejected {base : Val} {a : Authority} {s u : Cpu} (c : Initial base a s)
    {events} (run : LinkedReplay (family base) a s events u) (ready : PeerResult base s u)
    (bad : basePoint (initialKey s) = none) :
    LinkedReplay (family base) a s (events ++ parentTrace restoreCode u) (execute restoreCode u) ∧
    PeerRejected s (execute restoreCode u) := by
  have h := ready.value
  rw [bad] at h
  change u.rip = base + 299#64 ∧ u.regs.get .rax = 5#64 at h
  have stack := ready.stack
  have returnedAt : u.regs.get .rsp + 296#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have frameAt : u.regs.get .rsp + 296#64 = (spills s).base := by
    rw [stack, spills_base]
    bv_omega
  have held q (inside : (returnSlot s).Contains q) :
      (byteView u.mem).cells q = (byteView s.mem).cells q :=
    view_cells _ _ q (ready.outside q (fun near => c.frameReturn q ⟨near, inside⟩))
  have link := read_word_on c.returnRead.valid held 0 (by change 8 ≤ 8; decide)
  change (byteView u.mem).read64 (s.regs.get .rsp + 0#64) =
    (byteView s.mem).read64 (s.regs.get .rsp + 0#64) at link
  simp only [BitVec.add_zero, ← byteView_read64] at link
  have destination : canonical (u.mem.readSize .q (u.regs.get .rsp + 296#64 + 48#64)) = true := by
    rw [returnedAt, link]
    exact c.returnCanonical
  have effect : execute restoreCode u = restoredState u 296#64 7 :=
    caller_leave_execution u 296#64 7 ready.live destination
  obtain ⟨sp, pc, restoredMem⟩ := restored_stack_and_link u 296#64 7

  have rights := c.executable .main
  have loaded := run.keeps_code ⟨rights.code, rights.separate⟩ (c.code .main)
  have checked : checkFragment 299 restoreCode = true := by decide +kernel
  have live : (execute restoreCode u).ms = none := by rw [effect,restored_live]; exact ready.live
  have path := fragment_replay checked h.1 loaded rights (restore_grants c ready.live stack) live
  refine ⟨run.append path,?_,?_,?_,?_,?_,live⟩
  · rw [effect,restored_status]; exact h.2
  · rw [effect,pc,returnedAt,link]
  · rw [effect,sp,stack]; bv_omega
  · intro i
    rw [effect,restored_register,frameAt]
    exact ready.saved c i
  · intro q away
    rw [effect,restoredMem]
    exact ready.outside q away

abbrev completePrefix (s u : Cpu) (events : List Event) (q : PointMul.Point) : Prefix s :=
  ⟨execute loadKey u,events ++ parentTrace loadKey u,q⟩

theorem peer_accepted {base : Val} {a : Authority} {s u : Cpu} (c : Initial base a s)
    {events} (run : LinkedReplay (family base) a s events u) (ready : PeerResult base s u)
    (bound : events.length ≤ LiftX.X86_64.stepBound + 24) {q : PointMul.Point} (ok : basePoint (initialKey s) = some q) :
    @Entry base a s (completePrefix s u events q) := by
  have h := ready.value
  rw [ok] at h
  dsimp only at h
  have read := loaded_limbs u ready.live
  have rights := c.executable .main
  have loaded := run.keeps_code ⟨rights.code, rights.separate⟩ (c.code .main)
  have checked : checkFragment 48 loadKey = true := by decide +kernel
  have path := fragment_replay checked h.1 loaded rights (input_grants c ready.live ready.input) read.live
  have facts : Entered base s (execute loadKey u) := by
    refine ⟨?_,read.input.trans ready.input,read.output.trans ready.output,read.stack.trans ready.stack,
      read.live,?_,?_,?_,?_⟩
    · rw [read.pc,h.1,BitVec.add_assoc]; rfl
    · rw [loaded_key_value _ ready.live,ready.input]
      unfold inputValue digestValue digestAt
      change EthLib.Base.ByteOrder.ofBE (AES128GHASH.RV64.octets (byteView u.mem) (s.regs.get .rsi) 32) =
        EthLib.Base.ByteOrder.ofBE (AES128GHASH.RV64.octets (byteView s.mem) (s.regs.get .rsi) 32)
      apply congrArg EthLib.Base.ByteOrder.ofBE
      unfold AES128GHASH.RV64.octets
      apply List.map_congr_left
      intro i hi
      have hit := caller_region_contains_offset (input s) c.inputRead.valid i (List.mem_range.mp hi)
      have preserved := ready.outside _ (fun inside => c.frameInput _ ⟨inside, hit⟩)
      simp only [byteView_read]
      exact congrArg UInt8.ofBitVec preserved


    · rw [read.memory]; exact ready.outside
    · rw [read.memory]; exact ready.held
    · rw [read.memory]; exact ready.saved c
  letI : Prefix s := completePrefix s u events q
  refine ⟨c,run.append path,facts,?_,ok,?_⟩
  · change (events ++ parentTrace loadKey u).length ≤ LiftX.X86_64.stepBound + 32
    rw [List.length_append,parent_trace_length]
    change events.length + 8 ≤ LiftX.X86_64.stepBound + 32
    omega
  · change PointAdd.X86_64.pointAt (execute loadKey u) _ = _
    unfold PointAdd.X86_64.pointAt
    rw [read.memory]
    exact h.2

end Crypto.Secp256k1.ECDH.X86_64
