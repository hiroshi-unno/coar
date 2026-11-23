; ModuleID = 'fcin/uint_wrap_nondet_true_fc.c'
source_filename = "fcin/uint_wrap_nondet_true_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@.str = private unnamed_addr constant [2 x i8] c"0\00", align 1, !dbg !0
@.str.1 = private unnamed_addr constant [4 x i8] c"u.c\00", align 1, !dbg !7
@.str.2 = private unnamed_addr constant [12 x i8] c"reach_error\00", align 1, !dbg !12

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @__p2a_wrap_u32(i32 noundef %0) #0 !dbg !27 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !32, !DIExpression(), !33)
  %3 = load i32, ptr %2, align 4, !dbg !34
  ret i32 %3, !dbg !35
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !36 {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 3, ptr noundef @.str.2) #3, !dbg !39
  unreachable, !dbg !39
}

; Function Attrs: nocallback noreturn nounwind
declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !40 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !44, !DIExpression(), !45)
    #dbg_declare(ptr %3, !46, !DIExpression(), !47)
    #dbg_declare(ptr %4, !48, !DIExpression(), !49)
  %6 = call i32 @__VERIFIER_nondet_uint(), !dbg !50
  store i32 %6, ptr %3, align 4, !dbg !51
    #dbg_declare(ptr %5, !52, !DIExpression(), !53)
  %7 = load i32, ptr %3, align 4, !dbg !54
  %8 = call i32 @__p2a_wrap_u32(i32 noundef %7), !dbg !55
  store i32 %8, ptr %5, align 4, !dbg !53
  %9 = load i32, ptr %5, align 4, !dbg !56
  %10 = icmp eq i32 %9, -1, !dbg !58
  br i1 %10, label %11, label %20, !dbg !59

11:                                               ; preds = %0
  %12 = load i32, ptr %5, align 4, !dbg !60
  %13 = add i32 %12, 1, !dbg !62
  %14 = call i32 @__p2a_wrap_u32(i32 noundef %13), !dbg !63
  store i32 %14, ptr %2, align 4, !dbg !64
  %15 = load i32, ptr %2, align 4, !dbg !65
  store i32 %15, ptr %5, align 4, !dbg !66
  %16 = load i32, ptr %5, align 4, !dbg !67
  %17 = icmp ne i32 %16, 0, !dbg !69
  br i1 %17, label %18, label %19, !dbg !70

18:                                               ; preds = %11
  call void @reach_error(), !dbg !71
  br label %19, !dbg !71

19:                                               ; preds = %18, %11
  br label %20, !dbg !72

20:                                               ; preds = %19, %0
  store i32 0, ptr %4, align 4, !dbg !73
  %21 = load i32, ptr %4, align 4, !dbg !74
  ret i32 %21, !dbg !75
}

declare i32 @__VERIFIER_nondet_uint() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback noreturn nounwind }

!llvm.dbg.cu = !{!17}
!llvm.module.flags = !{!19, !20, !21, !22, !23, !24, !25}
!llvm.ident = !{!26}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 13, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "fcin/uint_wrap_nondet_true_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "7a992d4284f6844ed79c56cf6ad081bb")
!3 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 16, elements: !5)
!4 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!5 = !{!6}
!6 = !DISubrange(count: 2)
!7 = !DIGlobalVariableExpression(var: !8, expr: !DIExpression())
!8 = distinct !DIGlobalVariable(scope: null, file: !2, line: 13, type: !9, isLocal: true, isDefinition: true)
!9 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 32, elements: !10)
!10 = !{!11}
!11 = !DISubrange(count: 4)
!12 = !DIGlobalVariableExpression(var: !13, expr: !DIExpression())
!13 = distinct !DIGlobalVariable(scope: null, file: !2, line: 13, type: !14, isLocal: true, isDefinition: true)
!14 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 96, elements: !15)
!15 = !{!16}
!16 = !DISubrange(count: 12)
!17 = distinct !DICompileUnit(language: DW_LANG_C11, file: !2, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !18, splitDebugInlining: false, nameTableKind: None)
!18 = !{!0, !7, !12}
!19 = !{i32 7, !"Dwarf Version", i32 5}
!20 = !{i32 2, !"Debug Info Version", i32 3}
!21 = !{i32 1, !"wchar_size", i32 4}
!22 = !{i32 8, !"PIC Level", i32 2}
!23 = !{i32 7, !"PIE Level", i32 2}
!24 = !{i32 7, !"uwtable", i32 2}
!25 = !{i32 7, !"frame-pointer", i32 2}
!26 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!27 = distinct !DISubprogram(name: "__p2a_wrap_u32", scope: !2, file: !2, line: 6, type: !28, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !31)
!28 = !DISubroutineType(types: !29)
!29 = !{!30, !30}
!30 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!31 = !{}
!32 = !DILocalVariable(name: "v", arg: 1, scope: !27, file: !2, line: 6, type: !30)
!33 = !DILocation(line: 6, column: 42, scope: !27)
!34 = !DILocation(line: 8, column: 10, scope: !27)
!35 = !DILocation(line: 8, column: 3, scope: !27)
!36 = distinct !DISubprogram(name: "reach_error", scope: !2, file: !2, line: 11, type: !37, scopeLine: 12, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17)
!37 = !DISubroutineType(types: !38)
!38 = !{null}
!39 = !DILocation(line: 13, column: 3, scope: !36)
!40 = distinct !DISubprogram(name: "main", scope: !2, file: !2, line: 19, type: !41, scopeLine: 20, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !31)
!41 = !DISubroutineType(types: !42)
!42 = !{!43}
!43 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!44 = !DILocalVariable(name: "p2a_w", scope: !40, file: !2, line: 21, type: !30)
!45 = !DILocation(line: 21, column: 16, scope: !40)
!46 = !DILocalVariable(name: "p2a_r", scope: !40, file: !2, line: 22, type: !30)
!47 = !DILocation(line: 22, column: 16, scope: !40)
!48 = !DILocalVariable(name: "__retres", scope: !40, file: !2, line: 23, type: !43)
!49 = !DILocation(line: 23, column: 7, scope: !40)
!50 = !DILocation(line: 24, column: 11, scope: !40)
!51 = !DILocation(line: 24, column: 9, scope: !40)
!52 = !DILocalVariable(name: "u", scope: !40, file: !2, line: 25, type: !30)
!53 = !DILocation(line: 25, column: 16, scope: !40)
!54 = !DILocation(line: 25, column: 35, scope: !40)
!55 = !DILocation(line: 25, column: 20, scope: !40)
!56 = !DILocation(line: 26, column: 7, scope: !57)
!57 = distinct !DILexicalBlock(scope: !40, file: !2, line: 26, column: 7)
!58 = !DILocation(line: 26, column: 9, scope: !57)
!59 = !DILocation(line: 26, column: 7, scope: !40)
!60 = !DILocation(line: 27, column: 28, scope: !61)
!61 = distinct !DILexicalBlock(scope: !57, file: !2, line: 26, column: 25)
!62 = !DILocation(line: 27, column: 30, scope: !61)
!63 = !DILocation(line: 27, column: 13, scope: !61)
!64 = !DILocation(line: 27, column: 11, scope: !61)
!65 = !DILocation(line: 28, column: 9, scope: !61)
!66 = !DILocation(line: 28, column: 7, scope: !61)
!67 = !DILocation(line: 29, column: 9, scope: !68)
!68 = distinct !DILexicalBlock(scope: !61, file: !2, line: 29, column: 9)
!69 = !DILocation(line: 29, column: 11, scope: !68)
!70 = !DILocation(line: 29, column: 9, scope: !61)
!71 = !DILocation(line: 29, column: 18, scope: !68)
!72 = !DILocation(line: 30, column: 3, scope: !61)
!73 = !DILocation(line: 31, column: 12, scope: !40)
!74 = !DILocation(line: 32, column: 10, scope: !40)
!75 = !DILocation(line: 32, column: 3, scope: !40)
