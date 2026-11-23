; ModuleID = 'BallRajamani-SPIN2000-Fig1_Ptr2ArrFC.c'
source_filename = "BallRajamani-SPIN2000-Fig1_Ptr2ArrFC.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-unknown-linux-gnu"

@.str = private unnamed_addr constant [2 x i8] c"0\00", align 1, !dbg !0
@.str.1 = private unnamed_addr constant [29 x i8] c"BallRajamani-SPIN2000-Fig1.c\00", align 1, !dbg !7
@.str.2 = private unnamed_addr constant [12 x i8] c"reach_error\00", align 1, !dbg !12
@g = dso_local global i32 0, align 4, !dbg !17

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @__p2a_wrap_s32(i32 noundef %0) #0 !dbg !31 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !35, !DIExpression(), !36)
  %3 = load i32, ptr %2, align 4, !dbg !37
  ret i32 %3, !dbg !38
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !39 {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 3, ptr noundef @.str.2) #4, !dbg !42
  unreachable, !dbg !42
}

; Function Attrs: nocallback noreturn nounwind
declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @A(i32 noundef %0, i32 noundef %1) #0 !dbg !43 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
    #dbg_declare(ptr %3, !46, !DIExpression(), !47)
  store i32 %1, ptr %4, align 4
    #dbg_declare(ptr %4, !48, !DIExpression(), !49)
    #dbg_declare(ptr %5, !50, !DIExpression(), !51)
  %6 = load i32, ptr %3, align 4, !dbg !52
  %7 = icmp ne i32 %6, 0, !dbg !52
  br i1 %7, label %8, label %12, !dbg !54

8:                                                ; preds = %2
  %9 = load i32, ptr %4, align 4, !dbg !55
  %10 = load i32, ptr %3, align 4, !dbg !56
  %11 = call i32 @A(i32 noundef %9, i32 noundef %10), !dbg !57
  br label %14, !dbg !57

12:                                               ; preds = %2
  %13 = load i32, ptr %4, align 4, !dbg !58
  store i32 %13, ptr @g, align 4, !dbg !59
  br label %14

14:                                               ; preds = %12, %8
  store i32 0, ptr %5, align 4, !dbg !60
  %15 = load i32, ptr %5, align 4, !dbg !61
  ret i32 %15, !dbg !62
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !63 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !66, !DIExpression(), !67)
    #dbg_declare(ptr %3, !68, !DIExpression(), !69)
  %6 = call i32 @__VERIFIER_nondet_int(), !dbg !70
  store i32 %6, ptr %2, align 4, !dbg !71
    #dbg_declare(ptr %4, !72, !DIExpression(), !73)
  %7 = load i32, ptr %2, align 4, !dbg !74
  %8 = call i32 @__p2a_wrap_s32(i32 noundef %7), !dbg !75
  store i32 %8, ptr %4, align 4, !dbg !73
    #dbg_declare(ptr %5, !76, !DIExpression(), !77)
  %9 = load i32, ptr %4, align 4, !dbg !78
  %10 = icmp ne i32 %9, 0, !dbg !79
  %11 = xor i1 %10, true, !dbg !79
  %12 = zext i1 %11 to i32, !dbg !79
  store i32 %12, ptr %5, align 4, !dbg !77
  %13 = load i32, ptr %4, align 4, !dbg !80
  %14 = load i32, ptr %5, align 4, !dbg !81
  %15 = call i32 @A(i32 noundef %13, i32 noundef %14), !dbg !82
  %16 = load i32, ptr %4, align 4, !dbg !83
  %17 = load i32, ptr %5, align 4, !dbg !84
  %18 = call i32 @A(i32 noundef %16, i32 noundef %17), !dbg !85
  %19 = load i32, ptr %4, align 4, !dbg !86
  %20 = icmp ne i32 %19, 0, !dbg !86
  br i1 %20, label %21, label %23, !dbg !88

21:                                               ; preds = %0
  br label %22, !dbg !89

22:                                               ; preds = %21
    #dbg_label(!90, !92)
  call void @reach_error(), !dbg !93
  call void @abort() #5, !dbg !95
  unreachable, !dbg !95

23:                                               ; preds = %0
  store i32 0, ptr %3, align 4, !dbg !96
  %24 = load i32, ptr %3, align 4, !dbg !97
  ret i32 %24, !dbg !98
}

declare i32 @__VERIFIER_nondet_int() #2

; Function Attrs: noreturn nounwind
declare void @abort() #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="pentium4" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="pentium4" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="pentium4" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="pentium4" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nocallback noreturn nounwind }
attributes #5 = { noreturn nounwind }

!llvm.dbg.cu = !{!19}
!llvm.module.flags = !{!22, !23, !24, !25, !26, !27, !28, !29}
!llvm.ident = !{!30}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 15, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "BallRajamani-SPIN2000-Fig1_Ptr2ArrFC.c", directory: "/runs/direct/C_Mod/sr0891", checksumkind: CSK_MD5, checksum: "250c6ada0e7b2731e0c72891508fbdb8")
!3 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 16, elements: !5)
!4 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!5 = !{!6}
!6 = !DISubrange(count: 2)
!7 = !DIGlobalVariableExpression(var: !8, expr: !DIExpression())
!8 = distinct !DIGlobalVariable(scope: null, file: !2, line: 15, type: !9, isLocal: true, isDefinition: true)
!9 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 232, elements: !10)
!10 = !{!11}
!11 = !DISubrange(count: 29)
!12 = !DIGlobalVariableExpression(var: !13, expr: !DIExpression())
!13 = distinct !DIGlobalVariable(scope: null, file: !2, line: 15, type: !14, isLocal: true, isDefinition: true)
!14 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 96, elements: !15)
!15 = !{!16}
!16 = !DISubrange(count: 12)
!17 = !DIGlobalVariableExpression(var: !18, expr: !DIExpression())
!18 = distinct !DIGlobalVariable(name: "g", scope: !19, file: !2, line: 21, type: !21, isLocal: false, isDefinition: true)
!19 = distinct !DICompileUnit(language: DW_LANG_C11, file: !2, producer: "clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !20, splitDebugInlining: false, nameTableKind: None)
!20 = !{!0, !7, !12, !17}
!21 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!22 = !{i32 1, !"NumRegisterParameters", i32 0}
!23 = !{i32 7, !"Dwarf Version", i32 5}
!24 = !{i32 2, !"Debug Info Version", i32 3}
!25 = !{i32 1, !"wchar_size", i32 4}
!26 = !{i32 8, !"PIC Level", i32 2}
!27 = !{i32 7, !"PIE Level", i32 2}
!28 = !{i32 7, !"uwtable", i32 2}
!29 = !{i32 7, !"frame-pointer", i32 2}
!30 = !{!"clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)"}
!31 = distinct !DISubprogram(name: "__p2a_wrap_s32", scope: !2, file: !2, line: 8, type: !32, scopeLine: 9, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19, retainedNodes: !34)
!32 = !DISubroutineType(types: !33)
!33 = !{!21, !21}
!34 = !{}
!35 = !DILocalVariable(name: "v", arg: 1, scope: !31, file: !2, line: 8, type: !21)
!36 = !DILocation(line: 8, column: 24, scope: !31)
!37 = !DILocation(line: 10, column: 10, scope: !31)
!38 = !DILocation(line: 10, column: 3, scope: !31)
!39 = distinct !DISubprogram(name: "reach_error", scope: !2, file: !2, line: 13, type: !40, scopeLine: 14, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19)
!40 = !DISubroutineType(types: !41)
!41 = !{null}
!42 = !DILocation(line: 15, column: 3, scope: !39)
!43 = distinct !DISubprogram(name: "A", scope: !2, file: !2, line: 22, type: !44, scopeLine: 23, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19, retainedNodes: !34)
!44 = !DISubroutineType(types: !45)
!45 = !{!21, !21, !21}
!46 = !DILocalVariable(name: "a1", arg: 1, scope: !43, file: !2, line: 22, type: !21)
!47 = !DILocation(line: 22, column: 11, scope: !43)
!48 = !DILocalVariable(name: "a2", arg: 2, scope: !43, file: !2, line: 22, type: !21)
!49 = !DILocation(line: 22, column: 19, scope: !43)
!50 = !DILocalVariable(name: "__retres", scope: !43, file: !2, line: 24, type: !21)
!51 = !DILocation(line: 24, column: 7, scope: !43)
!52 = !DILocation(line: 25, column: 7, scope: !53)
!53 = distinct !DILexicalBlock(scope: !43, file: !2, line: 25, column: 7)
!54 = !DILocation(line: 25, column: 7, scope: !43)
!55 = !DILocation(line: 25, column: 13, scope: !53)
!56 = !DILocation(line: 25, column: 16, scope: !53)
!57 = !DILocation(line: 25, column: 11, scope: !53)
!58 = !DILocation(line: 25, column: 30, scope: !53)
!59 = !DILocation(line: 25, column: 28, scope: !53)
!60 = !DILocation(line: 27, column: 12, scope: !43)
!61 = !DILocation(line: 28, column: 10, scope: !43)
!62 = !DILocation(line: 28, column: 3, scope: !43)
!63 = distinct !DISubprogram(name: "main", scope: !2, file: !2, line: 31, type: !64, scopeLine: 32, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19, retainedNodes: !34)
!64 = !DISubroutineType(types: !65)
!65 = !{!21}
!66 = !DILocalVariable(name: "p2a_r", scope: !63, file: !2, line: 33, type: !21)
!67 = !DILocation(line: 33, column: 7, scope: !63)
!68 = !DILocalVariable(name: "__retres", scope: !63, file: !2, line: 34, type: !21)
!69 = !DILocation(line: 34, column: 7, scope: !63)
!70 = !DILocation(line: 35, column: 11, scope: !63)
!71 = !DILocation(line: 35, column: 9, scope: !63)
!72 = !DILocalVariable(name: "g_0", scope: !63, file: !2, line: 36, type: !21)
!73 = !DILocation(line: 36, column: 7, scope: !63)
!74 = !DILocation(line: 36, column: 28, scope: !63)
!75 = !DILocation(line: 36, column: 13, scope: !63)
!76 = !DILocalVariable(name: "h", scope: !63, file: !2, line: 37, type: !21)
!77 = !DILocation(line: 37, column: 7, scope: !63)
!78 = !DILocation(line: 37, column: 13, scope: !63)
!79 = !DILocation(line: 37, column: 11, scope: !63)
!80 = !DILocation(line: 38, column: 5, scope: !63)
!81 = !DILocation(line: 38, column: 9, scope: !63)
!82 = !DILocation(line: 38, column: 3, scope: !63)
!83 = !DILocation(line: 39, column: 5, scope: !63)
!84 = !DILocation(line: 39, column: 9, scope: !63)
!85 = !DILocation(line: 39, column: 3, scope: !63)
!86 = !DILocation(line: 40, column: 7, scope: !87)
!87 = distinct !DILexicalBlock(scope: !63, file: !2, line: 40, column: 7)
!88 = !DILocation(line: 40, column: 7, scope: !63)
!89 = !DILocation(line: 40, column: 12, scope: !87)
!90 = !DILabel(scope: !91, name: "ERROR", file: !2, line: 41)
!91 = distinct !DILexicalBlock(scope: !87, file: !2, line: 40, column: 12)
!92 = !DILocation(line: 41, column: 5, scope: !91)
!93 = !DILocation(line: 42, column: 14, scope: !94)
!94 = distinct !DILexicalBlock(scope: !91, file: !2, line: 41, column: 12)
!95 = !DILocation(line: 43, column: 14, scope: !94)
!96 = !DILocation(line: 46, column: 12, scope: !63)
!97 = !DILocation(line: 47, column: 10, scope: !63)
!98 = !DILocation(line: 47, column: 3, scope: !63)
