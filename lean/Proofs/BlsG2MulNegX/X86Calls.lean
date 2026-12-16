import Proofs.BlsG2MulNegX.X86Boundary
import Proofs.BlsG2Mul.X86StandardChildCalls

namespace Crypto.BlsG2MulNegX.X86_64
open X86
open Crypto.BlsG2Mul.Standard.X86_64 (callAt called call_effect parentTrace)
open Crypto.BlsG2MulNegXImage
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem child_call_replay {base : Val} {auth : Authority} (s : Cpu) (off : Nat) (delta : Int)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 delta) = true)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (decode : decodeAt off = some (callAt off delta))
    (fit : off + 5 ≤ byteLength instructions) (small : off < 2^64)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ auth.writable p) :
    LinkedReplay (family base) auth s
      [(s.rip,callAt off delta,[⟨true,s.regs.get .rsp-8#64,8⟩])]
      (called base off delta s) := by
  let data : List DataAccess := [⟨true,s.regs.get .rsp-8#64,8⟩]
  have permission : PermittedAccesses auth s (callAt off delta) data := by
    constructor
    · intro p inside
      obtain ⟨j,range,rfl⟩ := inside
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
      apply authority.code
      change j < 5 at range
      omega
    · intro a belongs p hit
      obtain rfl := List.mem_singleton.mp belongs
      exact write p hit
  have fetched := fetch_loaded code pc small decode
  have followed := call_effect base off delta s pc live target
  rw [← followed]
  exact LinkedReplay.step (family := family base) (r := Image.main) live fetched
    (.ordinary (.directCall _ rfl)) rfl permission (.nil _)


def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src),3⟩
def literal : Instr := ⟨.lea .q .rsi {ripRel := true,disp := BitVec.ofInt 64 (x86ParameterDelta-27)},7⟩
def arguments : List Instr := [move .rbx .rsi,move .rbp .rdx,literal,move .rdx .rbx]
def changeSign : List Instr := [move .rdi .rbx,move .rsi .rbp]

theorem checked :
    checkFragment 0 capture = true ∧ checkFragment 14 arguments = true ∧
    decodeAt 30 = some (callAt 30 x86MulDelta) ∧ checkFragment 35 changeSign = true ∧
    decodeAt 41 = some (callAt 41 negDelta) ∧ checkFragment 46 restoreCaller = true ∧
    byteLength instructions = 61 := by
  rename_i profile
  obtain ⟨flag⟩ := profile
  cases flag <;> decide +kernel

#print axioms checked
#print axioms child_call_replay
end Crypto.BlsG2MulNegX.X86_64
