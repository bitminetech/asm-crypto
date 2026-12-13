import Models.HMACFinishProfiles
import Proofs.HMACSHA256.ARM64Finish
import Proofs.HMACSHA256.X86Finish
import Proofs.HMACSHA256.X86AcceleratedKeyCall

set_option maxRecDepth 8192

namespace Crypto.HMACSHA256.ARM64

open FinishProfile
open KeyProfile (System)
open Crypto.ARM64.Imported

inductive FinishCallSite where
  | inner
  | outer

def FinishCallSite.offset : FinishCallSite → Nat
  | .inner => armInnerCall
  | .outer => armOuterCall

def relocatedFinishCall (os : System) (fast : Bool) (base : Addr) (s : Arm64.State) : Arm64.State :=
  (s.writeReg64 .lr (s.pc + 4#64)).setPC (armSHATarget os fast base)

theorem relocated_finish_call (os : System) (fast : Bool) (base : Addr) (site : FinishCallSite)
    (s : Arm64.State) (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    runRange (armFinish os fast) site.offset 1 s = some (relocatedFinishCall os fast base s) := by
  have decoded : decodeRange (armFinish os fast) site.offset 1 =
      some [.bl (BitVec.ofInt 64 (armSHAOffset os fast - site.offset))] := by
    cases site <;> cases os <;> cases fast <;> decide +kernel
  unfold runRange
  rw [decoded]
  simp only [Option.map_some, runDecoded, Arm64.execInstWithSvc, relocatedFinishCall, armSHATarget,
    pc, BitVec.add_assoc]
  cases site <;> cases os <;> cases fast <;> rfl

inductive FinishLocalRange : Nat → Nat → Prop where
  | prologue : FinishLocalRange 0 7
  | innerArgs : FinishLocalRange 0x1c 3
  | header : FinishLocalRange 0x2c 6
  | mask : FinishLocalRange 0x44 4
  | pad : FinishLocalRange 0x54 16
  | outerArgs : FinishLocalRange 0x94 2
  | epilogue : FinishLocalRange 0xa0 7

theorem finish_local_decode (os : System) (fast : Bool) {off count : Nat} (part : FinishLocalRange off count) :
    decodeRange (armFinish os fast) off count = decodeRange finish off count := by
  cases part <;> cases os <;> cases fast <;> decide +kernel

theorem finish_local_run (os : System) (fast : Bool) {off count : Nat} (part : FinishLocalRange off count)
    (s : Arm64.State) :
    runRange (armFinish os fast) off count s = runRange finish off count s := by
  simp only [runRange, finish_local_decode os fast part]

end Crypto.HMACSHA256.ARM64

namespace Crypto.HMACSHA256.X86_64

open X86
open FinishProfile
open KeyProfile (System)

inductive FinishCallSite where
  | inner
  | outer

def FinishCallSite.offset : FinishCallSite → Nat
  | .inner => x86InnerCall
  | .outer => x86OuterCall

def finishCallInstruction (os : System) (fast : Bool) (site : FinishCallSite) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (x86SHAOffset os fast - site.offset - 5))), 5⟩

theorem finish_call_decode (os : System) (fast : Bool) (site : FinishCallSite) :
    decodeRange (x86Finish os fast) site.offset 1 = some [finishCallInstruction os fast site] := by
  cases site <;> cases os <;> cases fast <;> decide +kernel

theorem finish_call_target (os : System) (fast : Bool) (base : Val) (site : FinishCallSite) :
    base + BitVec.ofNat 64 site.offset + 5#64 +
      BitVec.ofInt 64 (x86SHAOffset os fast - site.offset - 5) = x86SHATarget os fast base := by
  simp only [x86SHATarget, BitVec.add_assoc]
  cases site <;> cases os <;> cases fast <;> rfl

end Crypto.HMACSHA256.X86_64
