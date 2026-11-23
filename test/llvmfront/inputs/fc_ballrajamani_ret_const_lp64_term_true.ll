; ModuleID = 'BallRajamani-SPIN2000-Fig1_false-unreach-call_Ptr2ArrFC.c'
source_filename = "BallRajamani-SPIN2000-Fig1_false-unreach-call_Ptr2ArrFC.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @A(i32 noundef %0, i32 noundef %1) #0 !dbg !14 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
    #dbg_declare(ptr %3, !18, !DIExpression(), !19)
  store i32 %1, ptr %4, align 4
    #dbg_declare(ptr %4, !20, !DIExpression(), !21)
    #dbg_declare(ptr %5, !22, !DIExpression(), !23)
  %6 = load i32, ptr %3, align 4, !dbg !24
  %7 = icmp ne i32 %6, 0, !dbg !24
  br i1 %7, label %8, label %12, !dbg !26

8:                                                ; preds = %2
  %9 = load i32, ptr %4, align 4, !dbg !27
  %10 = load i32, ptr %3, align 4, !dbg !28
  %11 = call i32 @A(i32 noundef %9, i32 noundef %10), !dbg !29
  br label %14, !dbg !29

12:                                               ; preds = %2
  %13 = load i32, ptr %4, align 4, !dbg !30
  store i32 %13, ptr @g, align 4, !dbg !31
  br label %14

14:                                               ; preds = %12, %8
  store i32 0, ptr %5, align 4, !dbg !32
  %15 = load i32, ptr %5, align 4, !dbg !33
  ret i32 %15, !dbg !34
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !35 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !38, !DIExpression(), !39)
    #dbg_declare(ptr %3, !40, !DIExpression(), !41)
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !42
  store i32 %5, ptr %3, align 4, !dbg !41
    #dbg_declare(ptr %4, !43, !DIExpression(), !44)
  %6 = load i32, ptr %3, align 4, !dbg !45
  %7 = icmp ne i32 %6, 0, !dbg !46
  %8 = xor i1 %7, true, !dbg !46
  %9 = zext i1 %8 to i32, !dbg !46
  store i32 %9, ptr %4, align 4, !dbg !44
  %10 = load i32, ptr %3, align 4, !dbg !47
  %11 = load i32, ptr %4, align 4, !dbg !48
  %12 = call i32 @A(i32 noundef %10, i32 noundef %11), !dbg !49
  %13 = load i32, ptr %3, align 4, !dbg !50
  %14 = load i32, ptr %4, align 4, !dbg !51
  %15 = call i32 @A(i32 noundef %13, i32 noundef %14), !dbg !52
  %16 = load i32, ptr %3, align 4, !dbg !53
  %17 = icmp ne i32 %16, 0, !dbg !53
  br i1 %17, label %18, label %20, !dbg !55

18:                                               ; preds = %0
  br label %19, !dbg !55

19:                                               ; preds = %18
    #dbg_label(!56, !57)
  call void @__VERIFIER_error() #3, !dbg !58
  unreachable, !dbg !58

20:                                               ; preds = %0
  store i32 0, ptr %2, align 4, !dbg !59
  %21 = load i32, ptr %2, align 4, !dbg !60
  ret i32 %21, !dbg !61
}

declare i32 @__VERIFIER_nondet_int() #1

; Function Attrs: noreturn
declare void @__VERIFIER_error() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12}
!llvm.ident = !{!13}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "g", scope: !2, file: !3, line: 6, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "BallRajamani-SPIN2000-Fig1_false-unreach-call_Ptr2ArrFC.c", directory: "/runs/direct/C/tc0197", checksumkind: CSK_MD5, checksum: "92e1df1a1f05713f97315bd125a74360")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 7, !"Dwarf Version", i32 5}
!7 = !{i32 2, !"Debug Info Version", i32 3}
!8 = !{i32 1, !"wchar_size", i32 4}
!9 = !{i32 8, !"PIC Level", i32 2}
!10 = !{i32 7, !"PIE Level", i32 2}
!11 = !{i32 7, !"uwtable", i32 2}
!12 = !{i32 7, !"frame-pointer", i32 2}
!13 = !{!"clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)"}
!14 = distinct !DISubprogram(name: "A", scope: !3, file: !3, line: 7, type: !15, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !17)
!15 = !DISubroutineType(types: !16)
!16 = !{!5, !5, !5}
!17 = !{}
!18 = !DILocalVariable(name: "a1", arg: 1, scope: !14, file: !3, line: 7, type: !5)
!19 = !DILocation(line: 7, column: 11, scope: !14)
!20 = !DILocalVariable(name: "a2", arg: 2, scope: !14, file: !3, line: 7, type: !5)
!21 = !DILocation(line: 7, column: 19, scope: !14)
!22 = !DILocalVariable(name: "__retres", scope: !14, file: !3, line: 9, type: !5)
!23 = !DILocation(line: 9, column: 7, scope: !14)
!24 = !DILocation(line: 10, column: 7, scope: !25)
!25 = distinct !DILexicalBlock(scope: !14, file: !3, line: 10, column: 7)
!26 = !DILocation(line: 10, column: 7, scope: !14)
!27 = !DILocation(line: 10, column: 13, scope: !25)
!28 = !DILocation(line: 10, column: 16, scope: !25)
!29 = !DILocation(line: 10, column: 11, scope: !25)
!30 = !DILocation(line: 10, column: 30, scope: !25)
!31 = !DILocation(line: 10, column: 28, scope: !25)
!32 = !DILocation(line: 12, column: 12, scope: !14)
!33 = !DILocation(line: 13, column: 10, scope: !14)
!34 = !DILocation(line: 13, column: 3, scope: !14)
!35 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 16, type: !36, scopeLine: 17, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !17)
!36 = !DISubroutineType(types: !37)
!37 = !{!5}
!38 = !DILocalVariable(name: "__retres", scope: !35, file: !3, line: 18, type: !5)
!39 = !DILocation(line: 18, column: 7, scope: !35)
!40 = !DILocalVariable(name: "g_0", scope: !35, file: !3, line: 19, type: !5)
!41 = !DILocation(line: 19, column: 7, scope: !35)
!42 = !DILocation(line: 19, column: 13, scope: !35)
!43 = !DILocalVariable(name: "h", scope: !35, file: !3, line: 20, type: !5)
!44 = !DILocation(line: 20, column: 7, scope: !35)
!45 = !DILocation(line: 20, column: 13, scope: !35)
!46 = !DILocation(line: 20, column: 11, scope: !35)
!47 = !DILocation(line: 21, column: 5, scope: !35)
!48 = !DILocation(line: 21, column: 9, scope: !35)
!49 = !DILocation(line: 21, column: 3, scope: !35)
!50 = !DILocation(line: 22, column: 5, scope: !35)
!51 = !DILocation(line: 22, column: 9, scope: !35)
!52 = !DILocation(line: 22, column: 3, scope: !35)
!53 = !DILocation(line: 23, column: 7, scope: !54)
!54 = distinct !DILexicalBlock(scope: !35, file: !3, line: 23, column: 7)
!55 = !DILocation(line: 23, column: 7, scope: !35)
!56 = !DILabel(scope: !54, name: "ERROR", file: !3, line: 23)
!57 = !DILocation(line: 23, column: 12, scope: !54)
!58 = !DILocation(line: 23, column: 19, scope: !54)
!59 = !DILocation(line: 24, column: 12, scope: !35)
!60 = !DILocation(line: 25, column: 10, scope: !35)
!61 = !DILocation(line: 25, column: 3, scope: !35)
