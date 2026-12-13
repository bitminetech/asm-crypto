import Proofs.Ed25519Verify.X86EarlyExit

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte ReportedAccess ObservedByte)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText observedDataGrants)
open Crypto.Ed25519.Sign.X86_64 (seed_events)
open Native (Replay SafeEffect WriteEffect)

def setEqual : Instr := ⟨.setcc .e (.reg .rax), 3⟩
def expandFlag : Instr := ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩
def doneJump : Instr := ⟨.jmp (.rel 13), 2⟩
def doneSuccess : List Instr := [zeroStatus, doneJump]

theorem compare_checked : checkedFragment decode image 440 compareCode = true := by decide +kernel
theorem write_checked : checkedFragment decode image 493 [storeFlag, zeroStatus, doneJump] = true := by decide +kernel

private theorem set_effect (s : Cpu) (live : s.ms = none) :
    SafeEffect s setEqual [] := by
  have same (u : Cpu) (ready : u.ms = none) := step_setcc_reg (s := u) (len := 3) .e .rax (show Live u from ready)
  refine ⟨?_, fun m _ => ⟨.scalar .none, fun _ h => False.elim h, ?_, ?_⟩⟩
  · rw [setEqual, same s live]
    rfl
  · rw [setEqual, same s live]
    rfl
  · rw [setEqual, same s live, same {s with mem := m} live]
    rfl

private theorem expand_effect (s : Cpu) (live : s.ms = none) :
    SafeEffect s expandFlag [] := by
  have same (u : Cpu) (ready : u.ms = none) := step_movx (s := u) (len := 3)
    .zero .d .b .rax .rax (show Live u from ready)
  refine ⟨?_, fun m _ => ⟨.scalar .none, fun _ h => False.elim h, ?_, ?_⟩⟩
  · rw [expandFlag, same s live]
    rfl
  · rw [expandFlag, same s live]
    rfl
  · rw [expandFlag, same s live, same {s with mem := m} live]
    rfl

private theorem register_only {scope base offset i s} (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (text : loaded image base s)
    (held : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (decodeSite : decodeAt decode image offset = some i) (offsetFit : offset < 2^64)
    (range : offset + i.len ≤ byteLength image)
    (effect : SafeEffect s i []) : Replay scope s [(s.rip, i, [])] (step i s) := by
  have rights : CallAccess scope (ReportedAccess s.rip i []) := by
    refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
    · rintro p (⟨j, fit, rfl⟩ | ⟨a, h, _⟩)
      · change j < i.len at fit
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact held _ (by omega)
      · exact (List.not_mem_nil h).elim
    · rintro p ⟨a, h, _⟩
      exact (List.not_mem_nil h).elim
  exact .step ⟨decode, image, base, held, fetch_loaded text pc offsetFit decodeSite⟩ live effect rights (.nil _)

theorem flag_replay {scope base s} (live : s.ms = none) (pc : s.rip = base + 487#64)
    (text : loaded image base s)
    (held : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (stable : ∀ j < byteLength image, ¬scope.exclusive (base + BitVec.ofNat 64 j)) :
    Replay scope s [(base + 487#64, setEqual, []), (base + 490#64, expandFlag, [])]
      (execute flagCode s) := by
  have first := register_only live pc text held
    (show decodeAt decode image 487 = some setEqual from by decide +kernel)
    (by decide +kernel) (by decide +kernel) (set_effect s live)
  let t := step setEqual s
  have state : t = {s with regs := s.regs.set .rax (
        Value.writeView .b (s.regs.get .rax) (if s.flags.zf then 1 else 0)), rip := s.rip + 3#64} :=
    step_setcc_reg .e .rax (show Live s from live)
  have nextPC : t.rip = base + 490#64 := by
    rw [state]
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have nextLive : t.ms = none := state ▸ live
  have nextText : loaded image base t := fun j n =>
    (congrArg UInt8.ofBitVec (first.frame _ (stable j n))).trans (text j n)
  have second := register_only nextLive nextPC nextText held
    (show decodeAt decode image 490 = some expandFlag from by decide +kernel)
    (by decide +kernel) (by decide +kernel) (expand_effect t nextLive)
  have together := first.append second
  rw [pc, nextPC] at together
  exact together

#print axioms flag_replay

end Crypto.Ed25519.Verify.X86_64
