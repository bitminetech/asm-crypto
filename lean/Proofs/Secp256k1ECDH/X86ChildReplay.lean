import Proofs.Secp256k1ECDH.X86SetupReplay
import Proofs.Secp256k1PointMul.X86Replay

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Keccak256 (byteLength)
open ECDHImage.X86_64 (instructions)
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
    cases c <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
      (by first | exact trivial | exact ⟨⟨[], rfl, by simp⟩, trivial⟩)⟩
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

def mulEntered (s : Cpu) [Prefix s] := Child.multiply.entered (mulPrepared s)

theorem call_slot {base : Val} {a : Authority} {s t : Cpu} [Prefix s] (c : Entry base a s)
    (sp : t.regs.get .rsp = s.regs.get .rsp - 344#64) :
    ∀ p, DataByte ⟨true, t.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p := by
  have addr : t.regs.get .rsp - 8#64 = (frame s).base + 912#64 := by
    rw [sp]
    change s.regs.get .rsp - 344#64 - 8#64 = s.regs.get .rsp - 1264#64 + 912#64
    bv_omega
  rw [addr]
  exact permits_write c.stackWrite 912 8 (by change 920 ≤ 1264; decide)

theorem mul_call_replay {base : Val} {a : Authority} {s : Cpu}
    [Prefix s] (c : Entry base a s) (yes : valid (inputValue s) = true) :
    LinkedReplay (family base) a s
      (((prefixEvents s ++ parentTrace gate (entered s)) ++ parentTrace setupMul (tested s)) ++
      Child.multiply.events (mulPrepared s)) (mulEntered s) := by
  have setup := prepare_mul c yes
  have prior := ((entry_replay c).append (gate_replay c)).append (setup_replay c yes)
  have rights := c.executable .main
  have code := prior.keeps_code ⟨rights.code, rights.separate⟩ (c.code .main)
  exact prior.append (Child.multiply.replay setup.pc setup.live code rights (call_slot c setup.stack))

end Crypto.Secp256k1.ECDH.X86_64
