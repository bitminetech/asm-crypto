import Proofs.Ed25519PublicKey.X86ExpandPrefixAdmission
import Proofs.Ed25519PublicKey.X86LinkedScheduling

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (ObservedByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)

private theorem LinkedReplay.writesAllowed {windows base auth s out events}
    (path : LinkedReplay windows base auth s events out) :
    ∀ e ∈ events, ∀ p, ObservedByte e.2.2 true p → auth.writable p := by
  induction path with
  | nil => simp
  | step _ _ _ grants _ ih =>
    intro e member p written
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨a, present, mode, byte⟩ := written
      have permission := (grants.2 a present p byte).2
      simpa [mode] using permission
    · exact ih e later p written

theorem LinkedReplay.keepsReadOnly {windows base auth s out events}
    (path : LinkedReplay windows base auth s events out) (p : Val) (readOnly : ¬ auth.writable p) :
    out.mem.read p = s.mem.read p :=
  path.frame p (fun event present written => readOnly (path.writesAllowed event present p written))

theorem LinkedReplay.keepsText {windows base auth s out events} {image : List (Array UInt8)} {address : Val}
    (path : LinkedReplay windows base auth s events out) (text : loaded image address s)
    (code : CodeAuthority image address auth) : loaded image address out := by
  intro j inside
  let p := address + BitVec.ofNat 64 j
  have preserved := path.frame p (fun e present written =>
    code.separate p (code.code j inside).2 (path.writesAllowed e present p written))
  change UInt8.ofBitVec (out.mem.read p) = _
  rw [preserved]
  exact text j inside

structure CallerExpandMemory (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  top : PublicKeyEntryMemory base auth s
  linkedText : loaded (expandImage windows) (base + 1040#64) s
  code : CodeAuthority (expandImage windows) (base + 1040#64) auth
  stack : ∀ j < 384, canonical ((s.regs.get .rsp - 384#64) + BitVec.ofNat 64 j) = true ∧
    auth.writable ((s.regs.get .rsp - 384#64) + BitVec.ofNat 64 j)
  seed : ∀ j < 32, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rdi + BitVec.ofNat 64 j)
  sha : canonical ((base + 1040#64) + hashOffset windows) = true

set_option maxRecDepth 8192 in
theorem publicKeyExpand_entryMemory {windows base auth s} (c : CallerExpandMemory windows base auth s) :
    ExpandEntryMemory windows (base + 1040#64) auth (publicExpandEntry s) := by
  have entered := publicKeyExpandEntry_fromMemory c.top
  obtain ⟨_, path⟩ := publicKeyLinkedEntry_fromMemory (windows := windows) c.top
  have text := path.keepsText c.linkedText c.code
  refine ⟨entered.pc, entered.live, c.code, text, ?_, ?_, c.sha⟩
  · intro j fit
    rw [entered.stack, BitVec.sub_sub]
    exact c.stack j (by omega)
  · intro j fit
    rw [entered.seed]
    exact c.seed j fit

theorem publicKeyExpandPrefix_placement {windows base auth s} (c : CallerExpandMemory windows base auth s) :
    ExpandPrefixPlacement windows (base + 1040#64) auth (publicExpandEntry s) :=
  expandPrefix_fromMemory (publicKeyExpand_entryMemory c)

set_option maxRecDepth 8192 in
theorem expandPrefix_linkedPath {windows base auth s}
    (p : ExpandPrefixPlacement windows (imageBase windows base .expand) auth s) :
    LinkedPath windows base auth s (expandSHAEntry windows s) := by
  have save := LinkedPath.fromScalar (routine := .expand) (fun _ => rfl) (MachineSeedPath.fragment p.save)
  have header := LinkedPath.fromScalar (routine := .expand) (fun _ => rfl) (MachineSeedPath.fragment p.header)
  have payload := LinkedPath.fromScalar (routine := .expand) (fun _ => rfl) (MachineSeedPath.fragment p.payload)
  have args := LinkedPath.fromScalar (routine := .expand) (fun _ => rfl) (MachineSeedPath.fragment p.args)
  have call := Crypto.SHA512Block.X86_64.machineSeedCall_replays expandDecode (expandImage windows)
    (imageBase windows base .expand) auth _ 84 (hashOffset windows - 89#64) (by decide)
    (expand_decodes windows).2.2.2.2.1 p.call
  exact save.trans (header.trans (payload.trans (args.trans (LinkedPath.fromCall (routine := .expand) (fun _ => rfl) call))))

end Crypto.Ed25519.PublicKey.X86_64
