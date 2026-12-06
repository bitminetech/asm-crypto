import Proofs.Ed25519PublicKey.X86PointFieldCall

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.SHA512Block.X86_64 (MachineSeedPath MachineSeedAccess seedDecode)

def pointOwnFrame : PointOperation → Val
  | .addition => 584#64
  | .doubling => 392#64

def pointSaveCode (op : PointOperation) := callerEnter (pointOwnFrame op) 7
def pointReturnCode (op : PointOperation) := returnCode (pointOwnFrame op) 7
def pointTargetCode : List Instr := [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩]

private def operand (r : GPR) (off : Nat) := Operand.mem {base := some r, disp := BitVec.ofNat 64 off}

def snapshotWord (src : GPR) (srcOffset dstOffset : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (operand src srcOffset), if srcOffset = 0 then 3 else 4⟩,
    ⟨.mov .q (operand .rsp dstOffset) (.reg .rax), if dstOffset = 0 then 4 else if dstOffset < 128 then 5 else 8⟩]

def pointSnapshotLeft := (List.range 16).flatMap (fun i => snapshotWord .rsi (8*i) (8*i))
def pointSnapshotRight := (List.range 16).flatMap (fun i => snapshotWord .rdx (8*i) (128+8*i))

set_option maxRecDepth 8192 in
theorem pointFrame_decode (op : PointOperation) :
    ((pointImage op).take 7).mapM seedDecode = some (pointSaveCode op) ∧
    ((pointImage op).drop 7 |>.take 1).mapM seedDecode = some pointTargetCode ∧
    ((pointImage op).drop 8 |>.take 32).mapM seedDecode = some pointSnapshotLeft ∧
    ((pointImage op).drop (match op with | .addition => 144 | .doubling => 96)).mapM seedDecode =
      some (pointReturnCode op) := by cases op <;> decide +kernel

theorem pointAddRight_decode :
    ((pointImage .addition).drop 40 |>.take 32).mapM seedDecode = some pointSnapshotRight := by decide +kernel

def pointSaved (op : PointOperation) (s : Cpu) := run (pointSaveCode op) s
def pointTarget (op : PointOperation) (s : Cpu) := run pointTargetCode (pointSaved op s)
def pointLeft (op : PointOperation) (s : Cpu) := run pointSnapshotLeft (pointTarget op s)
def pointOperands (op : PointOperation) (s : Cpu) :=
  match op with
  | .addition => run pointSnapshotRight (pointLeft .addition s)
  | .doubling => pointLeft .doubling s

def pointFieldPrefix (op : PointOperation) (s : Cpu) : Nat → Cpu
  | 0 => pointOperands op s
  | n + 1 =>
    if valid : n < (pointCallList op).length then fieldCallReturned op ⟨n, valid⟩ (pointFieldPrefix op s n)
    else pointFieldPrefix op s n

def pointWorked (op : PointOperation) (s : Cpu) := pointFieldPrefix op s (pointCallList op).length
def pointReturned (op : PointOperation) (s : Cpu) := run (pointReturnCode op) (pointWorked op s)

abbrev PointAccess (op : PointOperation) := MachineSeedAccess seedDecode (pointImage op)
abbrev PointPath (op : PointOperation) := MachineSeedPath seedDecode (pointImage op)

structure PointEntryPlacement (op : PointOperation) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  save : PointAccess op base authority s (pointSaveCode op)
  setup : PointAccess op base authority (pointSaved op s) pointTargetCode
  left : PointAccess op base authority (pointTarget op s) pointSnapshotLeft
  right : op = .addition → PointAccess op base authority (pointLeft op s) pointSnapshotRight

structure PointCorePlacement (op : PointOperation) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  entry : PointEntryPlacement op base authority s
  calls : ∀ i : Fin (pointCallList op).length, PointCallAccess op i base authority (pointFieldPrefix op s i.val)
  ret : PointAccess op base authority (pointWorked op s) (pointReturnCode op)

structure PointCoreExecution (op : PointOperation) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  entry : PointPath op base authority s (pointOperands op s)
  calls : ∀ i : Fin (pointCallList op).length, PointCallPath op i base authority (pointFieldPrefix op s i.val)
  ret : PointPath op base authority (pointWorked op s) (pointReturned op s)

attribute [local irreducible] run pointFieldPrefix

set_option maxRecDepth 8192 in
theorem pointCore_replays (op : PointOperation) (base : Val) (authority : Authority) (s : Cpu)
    (place : PointCorePlacement op base authority s) : PointCoreExecution op base authority s := by
  have saved := MachineSeedPath.fragment place.entry.save
  have setup := MachineSeedPath.fragment place.entry.setup
  have left := MachineSeedPath.fragment place.entry.left
  have entry : PointPath op base authority s (pointOperands op s) := by
    cases op
    · exact saved.trans (setup.trans (left.trans (MachineSeedPath.fragment (place.entry.right rfl))))
    · exact saved.trans (setup.trans left)
  exact ⟨entry, fun i => pointCall_replays op i base authority _ (place.calls i), MachineSeedPath.fragment place.ret⟩

end Crypto.Ed25519.PublicKey.X86_64
