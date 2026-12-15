import Proofs.Secp256k1Decompress.X86Start
import Proofs.Secp256k1PointAffine.X86Arguments
import Proofs.X86_64.Memory64

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (moveArgument addressArgument)
open DecompressImage.X86_64 (liftSite liftTarget affineSite affineTarget)

set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

inductive Child where
  | lift
  | affine

def Child.arguments : Child → List Instr
  | .lift => []
  | .affine => [moveArgument .rdi .rsp, addressArgument .rsi .rsp 96 5]

def Child.offset : Child → Nat
  | .lift => 29
  | .affine => 43

def Child.site : Child → Nat
  | .lift => liftSite
  | .affine => affineSite

def Child.target : Child → Nat
  | .lift => liftTarget
  | .affine => affineTarget

def Child.call (c : Child) : Instr := ⟨.call (.rel (BitVec.ofNat 64 (c.target - c.site - 5))), 5⟩

def Child.prepared (c : Child) (s : Cpu) : Cpu := execute c.arguments s

def Child.entered (c : Child) (s : Cpu) : Cpu := X86.step c.call (c.prepared s)

structure ChildArgs (c : Child) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 c.site
  stack : t.regs.get .rsp = s.regs.get .rsp
  first : t.regs.get .rdi = match (generalizing := false) c with | .lift => s.regs.get .rdi | .affine => s.regs.get .rsp
  result : t.regs.get .rsi = match (generalizing := false) c with | .lift => s.regs.get .rsi | .affine => s.regs.get .rsp + 96#64
  destination : t.regs.get .rbp = s.regs.get .rbp
  live : t.ms = none
  memory : t.mem = s.mem

theorem Child.args (c : Child) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 c.offset) (live : s.ms = none) :
    ChildArgs c base s (c.prepared s) := by
  cases c <;> constructor <;>
    simp (config := {decide := true}) [Child.prepared, Child.arguments, Child.offset, Child.site, execute, Crypto.Secp256k1.PointAffine.X86_64.move_state,
      Crypto.Secp256k1.PointAffine.X86_64.address_state, Crypto.Secp256k1.PointAffine.X86_64.withArgument,
      live, Regs.get_set_ne, pc, liftSite, affineSite, BitVec.add_assoc]

structure ChildEntered (c : Child) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 c.target
  link : t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (c.site + 5)
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  first : t.regs.get .rdi = match (generalizing := false) c with | .lift => s.regs.get .rdi | .affine => s.regs.get .rsp
  result : t.regs.get .rsi = match (generalizing := false) c with | .lift => s.regs.get .rsi | .affine => s.regs.get .rsp + 96#64
  destination : t.regs.get .rbp = s.regs.get .rbp
  live : t.ms = none
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (c.site + 5))

theorem Child.entry (c : Child) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 c.offset) (live : s.ms = none)
    (canonicalTarget : canonical (base + BitVec.ofNat 64 c.target) = true) :
    ChildEntered c base s (c.entered s) := by
  let a := c.prepared s
  have args : ChildArgs c base s a := c.args pc live
  let displacement := BitVec.ofNat 64 (c.target - c.site - 5)
  have call : c.call = ⟨.call (.rel displacement), 5⟩ := by cases c <;> rfl
  have room (c : Child) : BitVec.ofNat 64 (c.site + 5) + BitVec.ofNat 64 (c.target - c.site - 5) =
      BitVec.ofNat 64 c.target := by cases c <;> decide +kernel
  have ret : a.rip + 5#64 = base + BitVec.ofNat 64 (c.site + 5) := by
    rw [args.pc, BitVec.add_assoc, show 5#64 = BitVec.ofNat 64 5 from rfl, ← BitVec.ofNat_add]
  have target : a.rip + 5#64 + displacement = base + BitVec.ofNat 64 c.target := by
    rw [ret, BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (c.site + 5) + BitVec.ofNat 64 (c.target - c.site - 5)) = _
    rw [room c]
  have effect : c.entered s = {a with
      regs := a.regs.set .rsp (s.regs.get .rsp - 8#64),
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (c.site + 5)),
      rip := base + BitVec.ofNat 64 c.target} := by
    unfold Child.entered
    change X86.step c.call a = _
    rw [call, step_call_rel _ args.live (target.symm ▸ canonicalTarget), target, ret, args.stack, args.memory]
    rfl
  rw [effect]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, args.live, rfl⟩
  · change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) _).readSize .q ((a.regs.set .rsp _).get .rsp) = _
    rw [Regs.get_set_same]
    exact Crypto.X86_64.read64_write64 _ _ _
  · change (a.regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsp = _
    exact Regs.get_set_same _ _ _
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans args.first
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans args.result
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbp)).trans args.destination

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Keccak256 (byteLength)
open DecompressImage.X86_64 (instructions)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (CodeAuthority localAccesses)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.P256.PointLoad.X86_64 (permits_write)

set_option maxRecDepth 23000
set_option maxHeartbeats 2000000

def Child.events (c : Child) (s : Cpu) :=
  parentTrace c.arguments s ++ [((c.prepared s).rip, c.call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]

theorem Child.replay (c : Child) {base : Val} {a : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 c.offset) (live : s.ms = none)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (family base) a s (c.events s) (c.entered s) := by
  let t := c.prepared s
  have args : ChildArgs c base s t := c.args pc live
  have checked : checkFragment c.offset c.arguments = true := by cases c <;> decide +kernel
  have grants : DataGrants a c.arguments s := by
    cases c
    · exact trivial
    · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have prior := fragment_replay checked pc code rights grants args.live
  have bytes : loaded instructions base t := prior.keeps_code ⟨rights.code, rights.separate⟩ code
  have lits : c.site < 2 ^ 64 ∧ c.site + c.call.len ≤ byteLength instructions := by cases c <;> decide +kernel
  have parsed : decodeAt c.site = some c.call := by cases c <;> decide +kernel
  have fetched := fetch_loaded bytes args.pc lits.1 parsed
  have obs : observes t c.call = some [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
    cases c <;> simp [observes, Child.call, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, args.stack]
  have access : PermittedAccesses a t c.call [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
    refine ⟨fetch_rights rights args.pc lits.2, ?_⟩
    intro i got p inside
    obtain rfl := List.mem_singleton.mp got
    exact slot p inside
  have ok : ParentForm c.call := by
    cases c <;> apply ParentForm.ordinary (.directCall _ rfl) <;> intro _ _ impossible <;> cases impossible
  exact prior.append (LinkedReplay.step (family := family base) (r := Image.main) args.live
    fetched ok obs access (.nil _))


end Crypto.Secp256k1.Decompress.X86_64
